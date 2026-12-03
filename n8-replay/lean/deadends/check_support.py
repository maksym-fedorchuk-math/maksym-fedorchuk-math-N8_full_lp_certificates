#!/usr/bin/env python3
"""Replay every archived anchored support certificate from N=8 job 3608536.

Requires Python 3, NumPy, and a C++17 compiler supporting __int128.
No LP solver is used. All JSON record rows and all saved outputs are read.
"""
import argparse
import ctypes as ct
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import zlib

import numpy as np


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text())


def json_hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def load_kernel(root):
    manifest = read(root/'manifest.json')
    saved = read(root/'support-proofs/geometry.json')
    sides = [s for k in range(2, 7) for s in combinations(range(7), k)]
    pairs = sides[:21]
    K = [[int(set(pair) <= set(side))-int(set(pairs[-1]) <= set(side))
          for pair in pairs[:-1]] for side in sides]
    need(manifest['support_test'] == 'anchored' and manifest['critical_policy']=='full-complementary-lp',
         'Wrong job modes')
    need(manifest['geometry']==saved['geometry'] and saved['geometry']['N']==8 and
         saved['geometry']['divisor_sha256']==json_hash(sides), 'Partition ordering differs')
    need(saved['format']==manifest['support_proof_format']=='anchored-integer-alternatives-v1', 'Support format')
    need(K==saved['K'] and json_hash(K)==manifest['kernel_sha256'], 'Pair-balance kernel differs from job')
    return np.array(K, dtype='i1')


def build_library(temp):
    library=Path(temp)/'check_records.so'
    subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',
                    str(Path(__file__).with_name('check_records.cpp')),'-o',str(library)],check=True)
    lib=ct.CDLL(str(library))
    lib.make_context.argtypes=[ct.c_void_p]*4+[ct.c_size_t,ct.c_int]
    lib.make_context.restype=ct.c_void_p
    lib.drop_context.argtypes=[ct.c_void_p]
    lib.check_batch.argtypes=[ct.c_void_p,ct.c_char_p,ct.c_size_t,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_size_t]
    return lib


def load_array(path, width):
    a = np.load(path,mmap_mode='r',allow_pickle=False)
    need(a.ndim==2 and a.dtype==np.uint8 and a.shape[1]==width and a.flags.c_contiguous, str(path))
    return a


def verify_exports(stage, parents, seen, summary, positive, count):
    key = 'maximal' if positive else 'deadends'
    exported = load_array(stage/(key+'.npy'), parents.shape[1])
    need(summary['counts'][key]==len(exported)==count, f'{stage}: {key} count mismatch')
    offset=0
    for first in range(0, len(parents), 131072):
        states=seen[first:first+131072]
        selector=states>127 if positive else (states>0)&(states<128)
        batch=parents[first:first+131072][selector]
        need(np.array_equal(batch,exported[offset:offset+len(batch)]), f'{stage}: {key} rows mismatch at {offset}')
        offset+=len(batch)
    need(offset==count, f'{stage}: {key} total mismatches')


def verify(root,k,K,lib,dump):
    dbpath=root/'support-proofs'/f'parents-{k:03}.sqlite'
    parent_dir=root/(f'size-{k:03}' if k else 'initial')
    stage=root/f'size-{k+1:03}'
    parents=load_array(parent_dir/'frontier.npy',k)
    summary=read(stage/'summary.json')
    need(summary['size']==k+1, 'Stage size mismatch')
    parents_info=read(parent_dir/'summary.json') if k else None
    need(len(parents)==(parents_info['frontier'] if k else 1),'Parent frontier count mismatch')
    seen=np.zeros(len(parents),dtype=np.uint8)
    if dump is not None:
        dump.mkdir(exist_ok=True,parents=True)
        extras=np.lib.format.open_memmap(dump/f'extra-{k:03}.npy',mode='w+',dtype=np.uint64,shape=(len(parents),2))
    else:
        extras=None
    context=lib.make_context(K.ctypes.data,parents.ctypes.data,seen.ctypes.data,
                             extras.ctypes.data if extras is not None else None,len(parents),k)
    need(context, 'Native context setup')
    result=[]
    out=np.zeros(3,dtype=np.int64)
    error=ct.create_string_buffer(512)
    try:
        db=sqlite3.connect(dbpath.resolve().as_uri()+'?mode=ro&immutable=1',uri=True)
        try:
            need(db.execute('PRAGMA integrity_check').fetchall()==[('ok',)], f'{dbpath}: database corrupt')
            waves=db.execute('SELECT wave,dead,maximal FROM waves ORDER BY wave').fetchall()
            need(len(waves)==summary['cascade_waves'], f'{stage}: wave count differs')
            need(db.execute('SELECT wave FROM batches EXCEPT SELECT wave FROM waves').fetchall()==[],f'{dbpath}: unsealed batches')
            for n,(w,expected_dead,expected_pos) in enumerate(waves,1):
                need(w==n, f'{stage}: nonconsecutive wave')
                dead=pos=childless=0
                for start,nd,np_,blob in db.execute('SELECT start,dead,maximal,records FROM batches WHERE wave=? ORDER BY start',(w,)):
                    data=zlib.decompress(blob)
                    success=lib.check_batch(context,data,len(data),w,out.ctypes.data,error,len(error))
                    need(success==0, f'{stage}, batch {start}: {error.value.decode()}')
                    d,p,e=map(int,out)
                    need((d,p)==(nd,np_),f'{stage}, wave {w}, batch {start}: counters differ')
                    dead+=d; pos+=p; childless+=e
                need((dead,pos)==(expected_dead,expected_pos),f'{stage}, wave {w}: counters differ')
                result.append(dict(wave=w,dead=dead,childless_dead=childless,positive=pos))
        finally:
            db.close()
    finally:
        lib.drop_context(context)
    if dump is not None:
        extras.flush()
        np.save(dump/f'wave-{k:03}.npy', seen)
    dead=sum(r['dead'] for r in result)
    pos=sum(r['positive'] for r in result)
    verify_exports(stage,parents,seen,summary,False,dead)
    verify_exports(stage,parents,seen,summary,True,pos)
    return dict(parent_size=k,parents=len(parents),dead=dead,positive=pos,
                childless_dead=sum(r['childless_dead'] for r in result),waves=result)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('run',type=Path)
    p.add_argument('--parents',type=int,nargs='+',default=list(range(13)))
    p.add_argument('--dump-state',type=Path,help='optionally save each row’s wave and its recorded extra-label mask')
    args=p.parse_args()
    K=load_kernel(args.run)
    need(len({*args.parents})==len(args.parents) and all(0<=n<=12 for n in args.parents),'Invalid sizes')
    reports=[]
    with tempfile.TemporaryDirectory() as temp:
        lib=build_library(temp)
        for k in args.parents:
            r=verify(args.run,k,K,lib,args.dump_state)
            print(json.dumps(r,separators=(',',':')),flush=True)
            reports.append(r)
    totals={name:sum(r[name] for r in reports) for name in ('dead','childless_dead','positive')}
    if sorted(args.parents)==list(range(13)):
        need(totals['dead']==14009192 and totals['positive']==0,'Aggregate counters disagree with run log')
    print(json.dumps(dict(totals=totals),separators=(',',':')),flush=True)


if __name__=='__main__':
    main()
