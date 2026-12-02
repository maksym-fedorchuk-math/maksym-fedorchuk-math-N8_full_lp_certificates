#!/usr/bin/env python3
"""Frozen Anton-Maksym divisor indexing, version 1 (Python/Sage compatible).

Represent each unordered split by the side omitting N-1. Sort that side
first by its cardinality, then lexicographically. Both sides must have
size >= 2. Indices are zero-based; both complementary tuples share an ID.
This is NOT the binary-mask numbering of the old PySAT script.
"""
from __future__ import annotations
import argparse
import hashlib
from itertools import combinations
import json
import operator
from pathlib import Path

SCHEME = 'anton-maksym/cardinality-lex/root-N-1/min-side-2/zero-based/v1'

def build_divisors(n):
    """Return (representatives, complements, both_sides_to_index)."""
    if isinstance(n, bool):
        raise ValueError('N must be an integer, not a boolean')
    n = operator.index(n)
    if n < 4:
        raise ValueError('N must be at least 4')
    divisors = tuple(s for k in range(2, n - 1)
                     for s in combinations(range(n - 1), k))
    divisors2 = tuple(tuple(v for v in range(n) if v not in s)
                      for s in divisors)
    divisors_dict = {side: i
                     for i, pair in enumerate(zip(divisors, divisors2))
                     for side in pair}
    assert len(divisors) == (1 << (n - 1)) - n - 1
    assert len(divisors_dict) == 2 * len(divisors)
    return divisors, divisors2, divisors_dict

def table_hash(n):
    """SHA256 of compact JSON of the ordered representative tuples.

    This serialization matches the representative-table hash used by the
    previously supplied witness program. Store N and SCHEME alongside it.
    """
    reps, _, _ = build_divisors(n)
    return hashlib.sha256(json.dumps(reps, separators=(',', ':')).encode('ascii')).hexdigest()

def side_to_index(n, side):
    vals = tuple(side)
    if any(isinstance(v, bool) or type(v).__name__ == 'bool_' for v in vals):
        raise ValueError('Boolean point labels are invalid')
    vals = tuple(sorted(operator.index(v) for v in vals))
    if len(set(vals)) != len(vals):
        raise ValueError('Repeated point label')
    if any(v < 0 or v >= n for v in vals) or not 2 <= len(vals) <= n - 2:
        raise ValueError('Invalid split side')
    return build_divisors(n)[2][vals]

def export_table(n, path):
    divisors, complements, index = build_divisors(n)
    data = {
        'scheme': SCHEME, 'N': n, 'index_origin': 0,
        'distinguished_point': n - 1,
        'ndivisors': len(divisors), 'table_sha256': table_hash(n),
        'representative_rule': 'side omitting N-1; NOT necessarily the smaller side',
        'ordering': 'increasing cardinality, then lexicographic tuple order',
        'divisors': [{'index': i, 'side': list(a), 'complement': list(b)}
                     for i, (a, b) in enumerate(zip(divisors, complements))],
        'side_to_index': {','.join(map(str, side)): i
                          for side, i in sorted(index.items())},
    }
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
    return data

def verify_installed_sage(n):
    """Run with sage -python. Fail instead of silently accepting a different table."""
    from sage.all import Subsets
    actual = tuple(tuple(sorted(int(v) for v in side))
                   for side in Subsets(range(n - 1))
                   if 2 <= len(side) <= n - 2)
    expected = build_divisors(n)[0]
    if actual != expected:
        raise RuntimeError('Installed Sage enumeration differs from the frozen table')
    return True

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--n', type=int, choices=(6, 7, 8, 9), default=9)
    parser.add_argument('--output', help='Write the full two-way JSON dictionary')
    parser.add_argument('--check-sage', action='store_true')
    args = parser.parse_args()
    if args.check_sage:
        verify_installed_sage(args.n)
        print('PASS: installed Sage ordering matches every frozen index')
    print('N=%s; ndivisors=%s; scheme=%s' %
          (args.n, len(build_divisors(args.n)[0]), SCHEME))
    print('table_sha256=' + table_hash(args.n))
    if args.output:
        export_table(args.n, args.output)
        print('Wrote ' + str(Path(args.output).resolve()))

if __name__ == '__main__':
    main()
