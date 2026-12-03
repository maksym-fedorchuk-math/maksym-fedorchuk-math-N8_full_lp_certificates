"""Construct the global Lean witness lookup and the staged reflection terms."""
import argparse
import json
from pathlib import Path


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    a=p.parse_args()
    root=a.build/'data'
    items=json.loads((root/'positive-pages.json').read_text())
    src=''.join(f'import {s["module"]}\n' for s in items)
    src+='namespace Overnight.PositiveSlots\n'
    src+='def bySize : Nat → Array Packed\n'
    for k in range(13):
        data=', '.join(s['module']+'.packed' for s in items if s['k']==k)
        src+=f'  | {k} => #[{data}]\n'
    src+='  | _ => #[]\nend Overnight.PositiveSlots\n'
    (root/'PositiveLookupData.lean').write_text(src)

if __name__=='__main__':main()
