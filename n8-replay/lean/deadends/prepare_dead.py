"""Read the indexed original SQLite witnesses and write reproducible Lean literals.

For regeneration of the state/dictionary inputs, see README.md. All integers in
the literal files occupy little-endian base-64 digits, shifted by one to avoid
NUL; single-byte partition labels and waves are shifted by one as well.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

N = 688307
DEAD = [0,0,0,0,0,0,12,343,13900790,107481,547,5,14]

def save(path,a):
    data=a.tobytes()
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()

def words(a,b):
    out=np.empty((len(a),20),dtype=np.uint8)
    for j in range(20):
        s=6*j
        if s<60: val=a>>s
        elif s==60: val=(a>>60)|(b<<4)
        else: val=b>>(s-64)
        out[:,j]=(val&63)+1
    return out

def digits(v,n):
    return np.stack([((v>>(6*j))&63)+1 for j in range(n)],axis=1).astype('uint8')

def bits_as_digits(bits):
    empty=np.zeros((len(bits),1),dtype=np.uint8)
    a=np.concatenate([bits,empty],axis=1).reshape(-1,20,6)
    return (a*np.array([1,2,4,8,16,32],dtype=np.uint8)).sum(axis=-1,dtype=np.uint8)+1

def prepare(run,state,dictionary,out,limit=400000):
    out.mkdir(parents=True,exist_ok=True)
    geom=json.loads((run/'support-proofs/geometry.json').read_text())
    ktab=np.array(geom['K'],dtype=np.int32)
    z=np.array(json.loads((dictionary/'vectors.json').read_text()),dtype=np.int32)
    if z.shape!=(N,20) or np.max(abs(z))>1023:
        raise ValueError('Invalid separator dictionary')
    b=(z+1024).astype(np.uint16)
    zz=np.stack([(b&63)+1, (b>>6)+1],axis=2).astype(np.uint8)
    zhash=save(out/'z.dat',zz)
    sign=np.zeros((N,40),dtype=np.uint8)
    for i in range(0,N,10000):
        dot=z[i:i+10000] @ ktab.T
        sign[i:i+len(dot),:20]=bits_as_digits(dot<0)
        sign[i:i+len(dot),20:]=bits_as_digits(dot>0)
    shash=save(out/'sign.dat',sign)
    chunks=[]
    for k,n in enumerate(DEAD):
        folder='initial' if k==0 else f'size-{k:03}'
        cells=np.load(run/folder/'frontier.npy',mmap_mode='r',allow_pickle=False)
        vec=np.fromfile(dictionary/f'vector-{k:03}.bin',dtype='<u4')
        wave=np.load(state/f'wave-{k:03}.npy',mmap_mode='r',allow_pickle=False)
        extra=np.load(state/f'extra-{k:03}.npy',mmap_mode='r',allow_pickle=False)
        if not(np.array_equal(wave!=0,vec!=0) and len(cells)==len(wave)==len(vec) and
               extra.shape==(len(vec),2) and np.count_nonzero(vec)==n and vec.max()<=N):
            raise ValueError(f'Inconsistent archived arrays at {k}')
        ids=np.flatnonzero(vec).astype(np.uint32)
        for a in range(0,n,limit):
            idx=ids[a:a+limit]
            w=wave[idx]
            v=vec[idx]-1
            ee=extra[idx]
            if (cells[idx]>=119).any() or (ee[:,1]>>55).any():
                raise ValueError('Partition or extra label beyond range')
            buf=np.column_stack([digits(idx,4),w+1,digits(v,4),cells[idx]+1,words(ee[:,0],ee[:,1])]).astype('uint8')
            name=f'DeadChunk{len(chunks):03}'
            h=save(out/(name+'.dat'),buf)
            chunks.append(dict(module=name,rows=len(idx),size=k,first=a,sha256=h))
        print(f'parent size {k}: {n:,} original witness tuples',flush=True)
    m=dict(z_sha256=zhash,sign_sha256=shash,rows=sum(DEAD),dictionary=N,chunks=chunks)
    (out/'dead-chunks.json').write_text(json.dumps(m,indent=2)+'\n')
    return m

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for arg in ['run','state','dictionary','out']: p.add_argument(arg,type=Path)
    a=p.parse_args()
    prepare(a.run,a.state,a.dictionary,a.out)
