"""Bounded ctypes batches. One nauty instance per serial MPI worker process."""
import ctypes as ct
from pathlib import Path
import threading
import numpy as np

class NativeCellGraph:
    _configuration=None
    _lock=threading.Lock()
    def __init__(self,g):
        self.n=g.n;self.d=g.d;self.divisors=g.divisors;self.index=g.index
        path=Path(__file__).with_name('native_cells.so')
        if not path.is_file():raise RuntimeError('Build native_cells.so with tools/build_native.py first')
        self.lib=ct.CDLL(str(path))
        self.lib.cells_init.argtypes=[ct.c_int,ct.c_int,ct.c_void_p]
        self.lib.cells_batch.argtypes=[ct.c_void_p,ct.c_size_t,ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p]
        self.lib.cells_extensions.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_size_t,ct.c_int,ct.c_void_p,ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p]
        self.lib.cells_cache_hits.restype=ct.c_uint64
        self.lib.cells_analyze.argtypes=[ct.c_void_p,ct.c_size_t,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_void_p]
        masks=np.asarray([sum(1<<v for v in s) for s in g.divisors],dtype=np.uint16)
        identity=(self.n,tuple(map(int,masks)))
        with self._lock:
            if self._configuration is not None and self._configuration!=identity:
                raise RuntimeError('Native backend supports one N/geometry per process')
            if self._configuration is None:
                self._check(self.lib.cells_init(self.n,self.d,masks.ctypes.data))
                type(self)._configuration=identity
    def _check(self,code):
        if code:raise RuntimeError(f'Native nauty validation failed: code={code}')
    def _array(self,cells):
        raw=np.asarray(cells)
        if raw.ndim!=2 or raw.shape[1]>self.d or (raw.size and (np.any(raw<0) or np.any(raw>=self.d))):
            raise ValueError('Invalid native cell batch')
        return np.ascontiguousarray(raw,dtype=np.uint8)
    def canonical_weights(self,cells):
        a=self._array(cells);out=np.empty_like(a);w=np.empty(len(a),dtype=np.uint64)
        with self._lock:self._check(self.lib.cells_batch(a.ctypes.data,len(a),a.shape[1],3,out.ctypes.data,w.ctypes.data))
        return out,w
    def canonical(self,cell):return tuple(map(int,self.canonical_weights(np.asarray(cell).reshape(1,-1))[0][0]))
    def weights(self,cells):
        a=self._array(cells);w=np.empty(len(a),dtype=np.uint64)
        with self._lock:self._check(self.lib.cells_batch(a.ctypes.data,len(a),a.shape[1],2,None,w.ctypes.data))
        return w
    def weight(self,cell):return int(self.weights(np.asarray(cell).reshape(1,-1))[0])
    def analyze(self,cells):
        a=self._array(cells);out=np.empty_like(a);w=np.empty(len(a),dtype=np.uint64)
        images=np.empty((len(a),self.d),dtype=np.uint8);roots=np.empty_like(images)
        with self._lock:self._check(self.lib.cells_analyze(a.ctypes.data,len(a),a.shape[1],out.ctypes.data,
            images.ctypes.data,roots.ctypes.data,w.ctypes.data))
        return out,images,roots,w
    def extensions(self,parents,good,parent_weights=None,orbit_batch=True):
        a=self._array(parents);p,k=a.shape;good=np.ascontiguousarray(good,dtype=np.uint8)
        if parent_weights is not None:
            pw=np.ascontiguousarray(parent_weights,dtype=np.uint64)
            if pw.shape!=(p,):raise ValueError('Parent weights shape mismatch')
        else:pw=None
        count=p*(len(good)-k);out=np.empty((count,k+1),dtype=np.uint8);stats=np.zeros(4,dtype=np.uint64)
        with self._lock:self._check(self.lib.cells_extensions(a.ctypes.data,pw.ctypes.data if pw is not None else None,p,k,
            good.ctypes.data,len(good),orbit_batch,out.ctypes.data,stats.ctypes.data))
        if stats[0]!=count:raise RuntimeError('Native generation lost labelled incidences')
        return out,{'raw_extensions':int(stats[0]),'canonical_representatives':int(stats[1]),
                    'parent_automorphism_calls':int(stats[2])}
