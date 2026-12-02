"""Only small control headers are pickled. Numerical payloads use MPI buffers."""
import time, traceback
import numpy as np
from storage import log
HEADER=41
DATA=42
MAX_BYTES=128<<20


def send(comm,dest,meta,arrays=()):
    a=[np.ascontiguousarray(x) for x in arrays]
    if any(x.dtype.hasobject for x in a):raise TypeError('Object arrays are forbidden')
    if sum(x.nbytes for x in a)>MAX_BYTES:raise ValueError('MPI message exceeds hard 128 MiB cap')
    comm.send((meta,[(x.dtype.str,x.shape) for x in a]),dest=dest,tag=HEADER)
    from mpi4py import MPI
    for x in a:comm.Send([x.view(np.uint8).reshape(-1),MPI.BYTE],dest=dest,tag=DATA)


def recv(comm,source=None):
    from mpi4py import MPI
    status=MPI.Status();meta,spec=comm.recv(source=MPI.ANY_SOURCE if source is None else source,tag=HEADER,status=status)
    rank=status.Get_source();arrays=[];total=0
    for dtype,shape in spec:
        dt=np.dtype(dtype);count=int(np.prod(shape,dtype=object))
        if dt.hasobject or count<0:raise ValueError('Invalid wire dtype/shape')
        total+=count*dt.itemsize
        if total>MAX_BYTES:raise ValueError('MPI message exceeds hard cap')
        a=np.empty(shape,dtype=dt)
        comm.Recv([a.view(np.uint8).reshape(-1),MPI.BYTE],source=rank,tag=DATA)
        arrays.append(a)
    return rank,meta,arrays


def worker_loop(comm,worker):
    while True:
        _,meta,arrays=recv(comm,0)
        if meta['op']=='stop':return
        try:
            result,outputs=worker.execute(meta,arrays)
            send(comm,0,{'ok':True,'result':result},outputs)
        except BaseException:
            send(comm,0,{'ok':False,'error':traceback.format_exc()});return


class Scheduler:
    def __init__(self,worker,comm=None,heartbeat=30):
        self.worker=worker;self.comm=comm;self.heartbeat=heartbeat
        self.workers=comm.Get_size()-1 if comm is not None else 1
    def map(self,label,jobs,accept,limit=None,progress=None):
        jobs=iter(jobs);count=0;start=last=time.monotonic()
        def suffix():return '; '+progress() if progress is not None else ''
        if self.comm is None:
            for meta,arrays in jobs:
                result,outputs=self.worker.execute(meta,arrays);accept(meta,result,outputs);count+=1
                if time.monotonic()-last>=self.heartbeat:
                    log(f'{label}: completed new batches={count}; elapsed={time.monotonic()-start:.1f}s'+suffix());last=time.monotonic()
        else:
            from mpi4py import MPI
            active={}
            for rank in range(1,1+min(self.workers,limit or self.workers)):
                task=next(jobs,None)
                if task is None:break
                meta,arrays=task;send(self.comm,rank,meta,arrays);active[rank]=meta
            while active:
                if self.comm.Iprobe(source=MPI.ANY_SOURCE,tag=HEADER):
                    rank,result,outputs=recv(self.comm)
                    if not result['ok']:raise RuntimeError(result['error'])
                    meta=active.pop(rank);accept(meta,result['result'],outputs);count+=1
                    task=next(jobs,None)
                    if task is not None:
                        meta,arrays=task;send(self.comm,rank,meta,arrays);active[rank]=meta
                else:time.sleep(.02)
                if time.monotonic()-last>=self.heartbeat:
                    log(f'{label}: completed new batches={count}; active={len(active)}; elapsed={time.monotonic()-start:.1f}s'+suffix());last=time.monotonic()
        log(f'{label}: complete; new batches={count}; wall={time.monotonic()-start:.3f}s'+suffix())
    def close(self):
        if self.comm is not None:
            for rank in range(1,self.comm.Get_size()):send(self.comm,rank,{'op':'stop'})
