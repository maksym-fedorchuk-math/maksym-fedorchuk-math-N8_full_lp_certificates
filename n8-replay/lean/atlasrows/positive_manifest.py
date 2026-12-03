"""Hash the original sparse lookup tables and actual printable Lean literals."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for buf in iter(lambda:f.read(1024*1024),b''):
            h.update(buf)
    return h.hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('raw',type=Path)
    p.add_argument('build',type=Path)
    p.add_argument('manifest',type=Path)
    a=p.parse_args()
    data=a.build/'data'
    pages=json.loads((data/'positive-pages.json').read_text())
    original={}
    for k in range(13):
        for kind in ('off','d','idx','perm'):
            key=f'{k:03}.{kind}'
            original[key]=digest(a.raw/key)
    for rec in pages:
        mod=rec['module']
        rec['index_sha256']=digest(data/f'{mod}.index')
        rec['entries_sha256']=digest(data/f'{mod}.entries')
    output={'positive_records':sum(x['records'] for x in pages),'raw_sha256':original,'pages':pages}
    a.manifest.write_text(json.dumps(output,indent=1)+'\n')

if __name__=='__main__':main()
