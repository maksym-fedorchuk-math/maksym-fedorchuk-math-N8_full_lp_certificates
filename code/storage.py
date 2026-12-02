"""Durable bounded I/O; no search-level arrays are materialized in RAM."""
from pathlib import Path
import json, os, shutil, subprocess, time
from collections import Counter
import numpy as np
from anton_cache_core import atomic_json


def log(message):
    print(time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),message,flush=True)


def syncdir(path):
    fd=os.open(str(path),os.O_RDONLY)
    try: os.fsync(fd)
    finally: os.close(fd)


def raw(path,dtype,shape,mode='r'):
    path=Path(path); dtype=np.dtype(dtype)
    expected=int(np.prod(shape,dtype=object))*dtype.itemsize
    if path.stat().st_size!=expected: raise ValueError(f'Wrong byte count: {path}')
    if not expected:return np.empty(shape,dtype=dtype)
    return np.memmap(path,dtype=dtype,shape=shape,mode=mode)


def allocate(path,bytes_count):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('wb') as f:f.truncate(bytes_count);f.flush();os.fsync(f.fileno())


def write_array(path,a):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_name(path.name+'.partial')
    with temp.open('wb') as f:
        np.ascontiguousarray(a).tofile(f);f.flush();os.fsync(f.fileno())
    os.replace(temp,path);syncdir(path.parent)


def header_offset(path):
    a=np.load(path,mmap_mode='r',allow_pickle=False)
    if a.dtype!=np.dtype('<i8') and a.dtype!=np.dtype('<u8'):raise ValueError('Weights must be 64-bit integers')
    return int(a.offset)


def run_helper(executable,args):
    r=subprocess.run([str(executable)]+list(map(str,args)),text=True,capture_output=True)
    if r.returncode:raise RuntimeError(f'disk_ops failed ({r.returncode}): {r.stderr[-4000:]}')
    return json.loads(r.stdout)


def done(path):return Path(str(path)+'.done.json')


def completed(path):
    marker=done(path)
    if not marker.exists():return None
    info=json.loads(marker.read_text())
    if not Path(path).exists():raise RuntimeError(f'Committed output missing: {path}')
    if Path(path).is_file() and Path(path).stat().st_size!=info['bytes']:
        raise RuntimeError(f'Committed output truncated: {path}')
    return info


def finish_file(temp,path,info):
    os.replace(temp,path);syncdir(Path(path).parent)
    info={**info,'bytes':Path(path).stat().st_size};atomic_json(done(path),info);syncdir(Path(path).parent)
    return info


class ResultTable:
    """pwrite data + fdatasync, then fsynced journal entry: killed jobs are retried."""
    def __init__(self,path,rows,width):
        self.path=Path(path);self.width=width;self.rows=rows
        self.path.parent.mkdir(parents=True,exist_ok=True)
        if not self.path.exists():allocate(self.path,rows*width)
        if self.path.stat().st_size!=rows*width:raise ValueError('Result table layout changed')
        self.fd=os.open(self.path,os.O_RDWR)
        self.jpath=Path(str(path)+'.journal');self.finished={};valid=0
        self.rows_done=0;self.timed_rows=0;self.phase_seconds=Counter();self.oracle_stats=Counter()
        self.worker_seconds=0.;self.cpu_seconds=0.;self.commit_session_seconds=0.
        if self.jpath.exists():
            with self.jpath.open('rb') as f:
                for line in f:
                    if not line.endswith(b'\n'):break
                    record=json.loads(line);valid+=len(line)
                    start=int(record['start']);count=int(record['count'])
                    if start<0 or count<0 or start+count>rows:raise ValueError('Corrupt result journal')
                    if start in self.finished:raise ValueError('Duplicate committed result range')
                    self.finished[start]=count
                    self.account(record)
            if self.jpath.stat().st_size!=valid:
                with self.jpath.open('r+b') as f:f.truncate(valid);f.flush();os.fsync(f.fileno())
        self.journal=self.jpath.open('ab',buffering=0)
        syncdir(self.path.parent)
    def commit(self,start,array,stats):
        started=time.perf_counter()
        a=np.ascontiguousarray(array,dtype=np.uint8)
        if a.ndim!=2 or a.shape[1]!=self.width:raise ValueError('Result width mismatch')
        count=len(a)
        if start in self.finished or start<0 or start+count>self.rows:raise ValueError('Overlapping/invalid result commit')
        data=memoryview(a).cast('B');offset=start*self.width
        while data:
            n=os.pwrite(self.fd,data,offset)
            if not n:raise OSError('Short pwrite')
            data=data[n:];offset+=n
        os.fdatasync(self.fd)
        record={'start':start,'count':count,'stats':stats}
        self.journal.write((json.dumps(record,separators=(',',':'))+'\n').encode());os.fsync(self.journal.fileno())
        self.finished[start]=count
        self.account(record)
        self.commit_session_seconds+=time.perf_counter()-started
    def account(self,record):
        self.rows_done+=record['count'];s=record.get('stats',{})
        self.oracle_stats.update(s.get('stats',{}))
        self.worker_seconds+=s.get('worker_seconds',0.);self.cpu_seconds+=s.get('cpu_seconds',0.)
        if 'phase_seconds' in s:
            self.timed_rows+=record['count'];self.phase_seconds.update(s['phase_seconds'])
    def profile(self):
        return {'completed_rows':self.rows_done,'total_rows':self.rows,'timed_rows':self.timed_rows,
                'worker_phase_seconds_sum':dict(self.phase_seconds),'oracle_stats':dict(self.oracle_stats),
                'worker_seconds_sum':self.worker_seconds,'cpu_seconds_sum':self.cpu_seconds,
                'commit_session_seconds':self.commit_session_seconds,
                'scope':'committed batches across resumes; phase timings only for timed_rows; commit time this process only'}
    def close(self):
        self.journal.close();os.close(self.fd)
    def assert_complete(self,batch):
        for start in range(0,self.rows,batch):
            if self.finished.get(start)!=min(batch,self.rows-start):
                raise RuntimeError(f'Uncommitted range at {start}')
