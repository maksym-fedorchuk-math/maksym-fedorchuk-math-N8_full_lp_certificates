#!/usr/bin/env python3
"""Replay sealed support waves with integer arithmetic, without an LP or Sage."""
import argparse
import json
import sqlite3
import sys
import zlib
from contextlib import closing
from functools import lru_cache
from pathlib import Path

import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "code"))
from anton_cache_core import Geometry, digest, mask_of
from unanchored_support import FORMAT as UNANCHORED_FORMAT, positive_subset
from support_proofs import FORMAT, masks, positive_on_parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def modular_rank(rows, prime=1009):
    pivots = {}
    for row in rows:
        v = [a % prime for a in row]
        for j,b in sorted(pivots.items()):
            if v[j]:
                scale = v[j]
                v = [(x-scale*y) % prime for x,y in zip(v,b)]
        j = next((i for i,x in enumerate(v) if x), None)
        if j is not None:
            inv = pow(v[j], -1, prime)
            pivots[j] = [(inv*x) % prime for x in v]
    return len(pivots)


def load_kernel(root):
    manifest = json.loads((root/'manifest.json').read_text())
    geo = Geometry(manifest['geometry']['N'], prepare_cycles=False)
    saved = json.loads((root/'support-proofs/geometry.json').read_text())
    K = saved['K']
    expected = UNANCHORED_FORMAT if manifest.get('support_test','anchored') == 'unanchored' else FORMAT
    check(saved['format'] == manifest['support_proof_format'] == expected, "Proof format mismatch")
    check(saved['geometry'] == geo.manifest == manifest['geometry'], "Geometry mismatch")
    check(digest(K) == manifest['kernel_sha256'] and len(K) == geo.d, "Incorrect kernel identity")
    m = len(K[0])
    check(all(len(r)==m and all(type(x) is int for x in r) for r in K), "Invalid kernel entries")
    check(all(sum(x*K[i][j] for i,x in row)==0 for row in geo.rows for j in range(m)), "M K differs from zero")
    dense_m = ([r.get(i,0) for i in range(geo.d)] for r in map(dict,geo.rows))
    check(modular_rank(K)==m and modular_rank(dense_m)==geo.d-m, "Kernel span check failed")
    return K


def replay(root, K, path, show, unanchored=False):
    k = int(path.stem.split('-')[1])
    source = root/(f'size-{k:03d}' if k else 'initial')
    parents = np.load(source/'frontier.npy',mmap_mode='r')
    stage = root/f'size-{k+1:03d}'
    # One byte per parent, bounded batches of evidence; 1=dead, 2=childless positive.
    seen = np.zeros(len(parents), dtype='u1')
    sign_masks = lru_cache(maxsize=1024)(lambda z:masks(K,z))
    dead = childless = maximal = 0
    with closing(sqlite3.connect(path.resolve().as_uri()+'?mode=ro',uri=True)) as db:
        db.execute('BEGIN')
        waves = list(db.execute("SELECT wave,dead,maximal FROM waves ORDER BY wave"))
        for number, (w,expected_dead,expected_pos) in enumerate(waves,1):
            check(w == number, "Nonconsecutive proof waves")
            wave_dead = wave_pos = 0
            for nd,np_,data in db.execute("SELECT dead,maximal,records FROM batches WHERE wave=? ORDER BY start",(w,)):
                batch_dead = batch_pos = 0
                for row,p,extra,kind,vec in json.loads(zlib.decompress(data)):
                    check(type(row) is int and 0<=row<len(parents) and len(p)==k, "Invalid parent ID")
                    check(all(type(i) is int and 0<=i<len(K) for i in p) and len(set(p))==k, "Invalid parent")
                    check(p==parents[row].tolist() and seen[row]==0, "Wrong or duplicate parent")
                    t=int(extra,16);pm=mask_of(p)
                    check(t>=0 and t.bit_length()<=len(K) and not t&pm, "Invalid extension mask")
                    if kind=='dead':
                        neg,pos=sign_masks(tuple(vec))
                        valid = ((pos & (pm|t)) == (pm|t)) if unanchored else (not neg & (pm|t) and pos & pm)
                        check(valid, f"Invalid separator at parent row {row}")
                        batch_dead+=1;childless+=int(t==0);seen[row]=1
                    else:
                        valid_positive = positive_subset if unanchored else positive_on_parent
                        check(kind=='positive' and t==0 and p and valid_positive(K,p,vec),
                              f"Invalid childless support at parent row {row}")
                        batch_pos+=1;seen[row]=2
                    if show[0]:
                        print(json.dumps(dict(parent_size=k,wave=w,parent_id=row,parent=p,
                                              allowed_extras_mask=extra,kind=kind,coefficients=vec)))
                        show[0]=False
                check((batch_dead,batch_pos)==(nd,np_), "Batch totals differ")
                wave_dead+=batch_dead;wave_pos+=batch_pos
            check((wave_dead,wave_pos)==(expected_dead,expected_pos), "Wave totals differ")
            dead+=wave_dead;maximal+=wave_pos
    if stage.is_dir():
        summary=json.loads((stage/'summary.json').read_text())
        check(summary['cascade_waves']==len(waves), "Completed stage missing proof waves")
        for flag,name,count in [(1,'deadends',dead),(2,'maximal',maximal)]:
            arr=np.load(stage/(name+'.npy'),mmap_mode='r')
            check(len(arr)==count==summary['counts'][name], "Stage totals differ")
            offset=0
            for start in range(0,len(seen),262144):
                select=seen[start:start+262144]==flag
                cells=parents[start:start+262144][select]
                check(np.array_equal(arr[offset:offset+len(cells)],cells), "Exported parent cells differ")
                offset+=len(cells)
    print(f"parent size {k}: waves={len(waves)} dead={dead} childless_dead={childless} childless_positive={maximal}")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run',type=Path)
    parser.add_argument('--parent-size',type=int)
    parser.add_argument('--show-first',action='store_true')
    args=parser.parse_args(); root=args.run
    K=load_kernel(root)
    paths=sorted((root/'support-proofs').glob('parents-*.sqlite'))
    stages={int(p.name.split('-')[1])-1 for p in root.glob('size-[0-9][0-9][0-9]') if p.is_dir()}
    if args.parent_size is not None:
        stages &= {args.parent_size}
        paths=[p for p in paths if int(p.stem.split('-')[1])==args.parent_size]
    check(paths and stages.issubset({int(p.stem.split('-')[1]) for p in paths}), "Missing proof archive")
    show=[args.show_first]
    for path in paths:
        replay(root,K,path,show,json.loads((root/'manifest.json').read_text()).get('support_test')=='unanchored')


if __name__=='__main__':
    main()
