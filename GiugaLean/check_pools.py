"""Regenerate the packed integers in Reference, Allocation and Pool in memory.

Optional, standard library only. Lean verifies those files without using this
script. It reads no external certificate and writes nothing to the source files.
"""
from math import isqrt, prod
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
T = 321053
Q = 740000


def sieve(limit):
    keep = bytearray([1]) * (limit + 1)
    keep[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if keep[p]:
            keep[p * p::p] = bytes((limit - p * p) // p + 1)
    return [p for p, flag in enumerate(keep) if flag]


def packed(xs, width):
    n = 0
    for p in reversed(xs):
        if not 0 <= p < 2 ** width:
            raise ValueError(f"{p} does not fit in {width} bits")
        n = (n << width) | p
    return n


def bits(xs):
    n = 0
    for p in xs:
        n |= 1 << p
    return n


def compare(name, expected):
    src = (HERE / name).read_text(encoding="utf-8")
    actual = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", src)]
    if len(actual) != len(expected):
        raise ValueError(f"Unexpected number of packed literals in {name}")
    for i, (x, y) in enumerate(zip(actual, expected), start=1):
        if x != y:
            raise ValueError(f"{name} differs at hexadecimal literal {i}")
    print(f"{name} matches all {len(expected)} packed integers.")


def allocation(reference, outside):
    # A recipient is charged to its first incompatible payer in the indicated
    # order. For this cutoff every payment fits wholly within one row.
    def weight(p):
        return (10**12 * T + p - 1) // p - 10**12

    remaining = set(outside)
    rows = {p: [] for p in reference}
    for p in sorted(reference[3:], key=lambda x: (x == 23, x)):
        spare = weight(p)
        for q in range(2 * p + 1, T + 1, 2 * p):
            if q in remaining:
                spare -= weight(q)
                if spare < 0:
                    raise ValueError(f"Insufficient credit at {p}")
                rows[p].append(q)
                remaining.remove(q)
    if remaining:
        raise ValueError(f"{len(remaining)} recipients still unpaid")
    code = 0
    for p in reversed(reference):
        for q in reversed(rows[p]):
            code = (code << 19) | q
        if len(rows[p]) >= 1024:
            raise ValueError(f"Row too long at {p}")
        code = (code << 10) | len(rows[p])
    return code


def main():
    all_primes = sieve(Q)
    eligible = [5, 7, 13] + [
        p for p in all_primes if p >= 17 and all((p - 1) % r for r in [5, 7, 13])
    ]
    reference = []
    first_blocker = {}
    for p in all_primes:
        if 5 <= p <= T and p not in first_blocker:
            reference.append(p)
            for q in range(2 * p + 1, T + 1, 2 * p):
                first_blocker.setdefault(q, p)
    outside = [p for p in eligible if p <= T and p in first_blocker]
    g = prod(reference)
    delta = sum(g // p for p in reference) - g
    small = prod(range(2, isqrt(T) + 1))
    inverses = [
        pow(prod(p for p in xs if p > isqrt(T)), -1, small)
        for xs in (reference, outside)
    ]
    compare("Reference.lean", [
        g, delta, packed(reference, 19), packed(outside, 19),
        bits(reference), bits(outside), *inverses,
        pow(prod(p - 1 for p in reference), -1, g),
        packed([first_blocker[p] for p in outside], 19),
    ])
    compare("Allocation.lean", [allocation(reference, outside)])
    chunks = [packed(eligible[i:i + 256], 20) for i in range(0, len(eligible), 256)]
    compare("Pool.lean", chunks + [bits(eligible)])
    print(f"Reference list {len(reference)}, outside list {len(outside)}, pool {len(eligible)}.")


if __name__ == "__main__":
    main()
