"""Pack positive child/permutation witnesses into printable ASCII for Lean."""
import argparse
import json
from pathlib import Path

import numpy as np

COUNTS = [1,3,14,93,835,9121,109660,1297444,13973757,109166,790,74,14]


def digits(values, width):
    a = values.copy()
    result = np.empty((a.size, width), dtype=np.uint8)
    for p in range(width):
        result[:,p] = ((a % 93) + 33).astype(np.uint8)
        a //= 93
    assert not np.any(a)
    return result.tobytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    out = args.build / "data"
    out.mkdir(exist_ok=True, parents=True)
    chunks = []
    for k, n in enumerate(COUNTS):
        name = f"{k:03}"
        off = np.fromfile(args.source/f"{name}.off", dtype="<u4")
        assert off.size == n+1 and off[0] == 0 and np.all(off[1:] >= off[:-1])
        idx = np.memmap(args.source/f"{name}.idx", dtype="<u4", mode="r")
        perm = np.memmap(args.source/f"{name}.perm", dtype="<u2", mode="r")
        assert off[-1] == len(idx) == len(perm)
        blk = 16384 if k==7 else 400000 if k==8 else 40000
        for start in range(0,n,blk):
            stop = min(n,start+blk)
            begin, end = int(off[start]), int(off[stop])
            mod = f"PosPage{len(chunks):03}"
            indexbytes = digits(off[start:stop+1] - begin,4)
            records = digits(idx[begin:end].astype(np.uint64)*40320 + perm[begin:end],6)
            (out/f"{mod}.index").write_bytes(indexbytes)
            (out/f"{mod}.entries").write_bytes(records)
            (out/f"{mod}.lean").write_text(f"""import PositiveEncoding
namespace Overnight.PositiveSlots.{mod}
def packed : Packed := ⟨(include_str "{mod}.index").toUTF8,(include_str "{mod}.entries").toUTF8⟩
end Overnight.PositiveSlots.{mod}
""")
            cm='Check'+mod
            (out/f"{cm}.lean").write_text(f"""import PositiveSlotCheck
import {mod}
namespace Overnight.PositiveSlots.{mod}
theorem checked : checkSpan {k} {start} packed {stop-start} = true := by native_decide
end Overnight.PositiveSlots.{mod}
""")
            chunks.append(dict(k=k,start=start,stop=stop,records=end-begin,module=mod))
        print(f"size {k} parents {n:,} positive slots {int(off[-1]):,}",flush=True)
    (out/'positive-pages.json').write_text(json.dumps(chunks,indent=1)+'\n')

if __name__ == "__main__":
    main()
