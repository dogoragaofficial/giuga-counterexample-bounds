"""Reproduce the six kernel-checked star packings in Other0.lean to Other5.lean.

Run python3 generate_other.py to compare the outputs without editing anything,
or add --write to regenerate the files next to this script. Uses only Python's
standard library. The formal coverage checks do not trust this sieve or solver.
"""
import argparse
from io import StringIO
from math import isqrt
from pathlib import Path

LIMIT = 740000
SCALE = 10**12
CASES = [
    ((3,), ()),
    ((5,), (3, 7)),
    ((5, 7), (3, 13)),
    ((7,), (3, 5, 11)),
    ((7, 11), (3, 5)),
    ((), (3, 5, 7)),
]


def odd_primes():
    flags = bytearray([1]) * (LIMIT + 1)
    for p in range(2, isqrt(LIMIT) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((LIMIT - p*p)//p + 1)
    return (p for p in range(3, LIMIT+1, 2) if flags[p])


prices = {p: (SCALE + p - 1) // p for p in odd_primes()}


def stars(required, absent):
    """Attach incompatible larger numbers while their full price still fits."""
    spare = {
        p: price for p, price in prices.items()
        if p not in required + absent and all((p-1) % r and (r-1) % p for r in required)
    }
    for p in required:
        yield p, []
    for p in spare:
        if not spare[p]:
            continue
        leaves = []
        for q in range(2*p+1, LIMIT+1, 2*p):
            if 0 < spare.get(q, 0) <= spare[p]:
                spare[p] -= spare[q]
                spare[q] = 0
                leaves.append(q)
        yield p, leaves


def chunks(rows, limit=3400):
    """Split at star boundaries to limit the memory used by kernel reduction."""
    count = 0
    current = []
    for p, leaves in rows:
        size = len(leaves) + 1
        if current and count + size > limit:
            yield current
            count = 0
            current = []
        current.append((p, leaves))
        count += size
    if current:
        yield current


def encode(rows):
    packed = mask = cost = 0
    for p, leaves in reversed(rows):
        if len(leaves) >= 4096:
            raise ValueError("star exceeds 12-bit leaf count")
        mask |= 1 << (p // 2)
        for q in reversed(leaves):
            packed = (packed << 19) + q // 2
            mask |= 1 << (q // 2)
        packed = (packed << 31) + (len(leaves) << 19) + p // 2
        cost += prices[p]
    return packed, mask, cost


def build(k, required, absent):
    out = StringIO()
    print(f'''import OtherCore
/-!
Case {k}. The listed mandatory primes are {required}. Excluded primes are {absent}.
Each chunk encodes a list of centers, leaf counts and leaf indices. A bit
in the checked mask identifies an odd number by its integer half.
-/
namespace Giuga.Other.Case{k}

set_option exponentiation.threshold 500000
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
set_option Elab.async false
''', file=out)
    total = coverage = 0
    instances = []
    for i, rows in enumerate(chunks(stars(required, absent))):
        packed, mask, cost = encode(rows)
        print(f'''private def r{i} := decodeRows {len(rows)} {packed:#x}
private def m{i} : Nat := {mask:#x}
private theorem c{i} : Good m{i} {cost} :=
  ⟨r{i}, by decide +kernel, by decide +kernel, by decide +kernel⟩
''', file=out)
        coverage |= mask
        total += cost
        instances.append(f'm{i}')
    proof = 'c0'
    for i in range(1, len(instances)):
        proof = f'Good.join ({proof}) c{i}'
    print(f'def mask : Nat := {coverage:#x}', file=out)
    print(f'theorem certified : Good mask {total} := by', file=out)
    print(f'  have hc := {proof}', file=out)
    print('  have hm : mask = ' + ' ||| '.join(instances) + ' := by decide +kernel', file=out)
    print('  rw [hm]\n  exact hc\n', file=out)
    print(f'end Giuga.Other.Case{k}', file=out)
    return out.getvalue()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    write = parser.parse_args().write
    for i, case in enumerate(CASES):
        target = Path(__file__).with_name(f'Other{i}.lean')
        result = build(i, *case)
        if write:
            target.write_bytes(result.encode('utf-8'))
        elif target.read_text(encoding='utf-8') != result:
            raise SystemExit(f'{target.name} differs')
        print(target.name, 'written' if write else 'matched')
