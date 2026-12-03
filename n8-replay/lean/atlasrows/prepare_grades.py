"""Encode orbit atlas status, parent death wave and upper masks as finite Lean data."""
from pathlib import Path
import hashlib
import json
import sys
import numpy as np

COUNTS=[1,3,14,93,835,9121,109660,1297444,13973757,109166,790,74,14]
LIMIT=400000
BASE=33
def write(root,name,data,hashes):
    blob=data.tobytes(order='C')
    (root/name).write_bytes(blob)
    hashes[name]=hashlib.sha256(blob).hexdigest()
    return f'(include_str "{name}").toUTF8'

def digits(x,width):
    return np.stack([BASE+((x>>(6*i))&63) for i in range(width)],axis=1).astype('u1')

def mask_digits(x):
    out=np.empty((len(x),20),dtype='u1')
    for g in range(20):
        b=6*g
        if b<60: word=x[:,0]>>b
        elif b==60: word=(x[:,0]>>60)|(x[:,1]<<4)
        else: word=x[:,1]>>(b-64)
        out[:,g]=BASE+(word&63)
    return out

def make(atlas,waves,dest):
    dest.mkdir(parents=True,exist_ok=True)
    hashes={};mods=[];by_k=[]
    for k,n in enumerate(COUNTS):
        tags=np.memmap(atlas/f'{k+1:03}.atlas',dtype='u1',mode='r',shape=(n,119))
        death=np.load(waves/f'wave-{k:03}.npy',mmap_mode='r',allow_pickle=False)
        extra=np.load(waves/f'extra-{k:03}.npy',mmap_mode='r',allow_pickle=False)
        assert death.shape==(n,) and extra.shape==(n,2)
        this=[]
        for b in range(0,n,LIMIT):
            e=min(n,b+LIMIT); mod=f'GradeChunk{len(mods):03}'
            tags0=tags[b:e]
            if np.any((tags0>59)&(tags0<253)) or np.any(death[b:e]>59):
                raise ValueError('Reserved status encoding')
            remap=np.arange(256,dtype='u1')
            remap[253:]=[0,60,61]
            table=remap[tags0]
            compact=k>=8
            if compact:
                has=(table!=0).any(axis=1)
                indices=has.cumsum(dtype='u4')*has
                offsets=write(dest,mod+'.directory',digits(indices,4),hashes)
                table=table[has]
            else:
                offsets='ByteArray.empty'
            ds=write(dest,mod+'.deaths',(BASE+death[b:e]).astype('u1'),hashes)
            ex=write(dest,mod+'.extras',mask_digits(extra[b:e]),hashes)
            grid=write(dest,mod+'.grid',(table+BASE).astype('u1'),hashes)
            (dest/(mod+'.lean')).write_text('import GradeCore\nnamespace Overnight.AtlasRows\n'+
                f'def {mod} : GradePage := ⟨{str(compact).lower()}, {offsets}, {grid}, {ds}, {ex}⟩\nend Overnight.AtlasRows\n')
            mods.append(mod);this.append(mod)
        by_k.append(this)
    (dest/'grade-hashes.json').write_text(json.dumps(hashes,indent=2)+'\n')
    (dest/'GradeDB.lean').write_text(''.join('import '+m+'\n' for m in mods)+
        'namespace Overnight.AtlasRows\ndef gradeDB : Array (Array GradePage) := #[\n'+
        ',\n'.join('  #['+', '.join(xs)+']' for xs in by_k)+'\n]\nend Overnight.AtlasRows\n')
    print(len(mods), 'pages;', len(hashes), 'encoded arrays')

if __name__=='__main__':
    make(*map(Path,sys.argv[1:]))
