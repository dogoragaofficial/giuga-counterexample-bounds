#!/usr/bin/env python3
"""Replay the numerical inputs to the strengthened 740,189 proof.

Run python3 -B tools/check_credits.py from the repository. Python 3.11
uses integer arithmetic throughout. Installing gmpy2 is optional and speeds
up large divisions. The only imported project code is the reader and
binomial verifier in check_tables.py. No Lean process or network is needed.

This arithmetic cross-check leaves the Lean trust model unchanged.
Use the separate release and Lean audits for source identity and theorem types.
"""

from collections import defaultdict
from functools import cache
from math import gcd, isqrt
import re

from check_tables import (LEAN, check_bases, check_taylor, lean_coefficients,
                          lean_rows, natural, require)

try:
    from gmpy2 import mpz as integer
except ImportError:
    integer = int

LIMIT = 740_000
W = 10_000
SCALE = 1023 * W
D = 65_536 * SCALE
UNIT = 10**16 * D
MAX_QUOTIENT = 47_438_781
BRANCHES = {"small": (16_943, 36), "high": (17_792, 45)}


def read(name):
    return (LEAN / (name + ".lean")).read_text(encoding="utf-8")


def unique(pattern, text):
    hit, = re.findall("^" + pattern + "$", text, re.M)
    return hit


def ordered(items, prefix, count):
    """Reject duplicate, missing, reordered or unreferenced data blocks."""
    require([item[0] for item in items] == [prefix + str(i) for i in range(count)],
            f"Malformed block sequence for {prefix}")


def unpack20(size, value):
    require(0 < size <= LIMIT and value.bit_length() <= 20 * size,
            "Invalid length or padding in a 20-bit sequence")
    # Two consecutive entries occupy exactly five little-endian bytes.
    data = value.to_bytes(5 * ((size + 1) // 2), "little")
    out = []
    for pos in range(0, len(data), 5):
        pair = int.from_bytes(data[pos:pos+5], "little")
        out.extend((pair & 0xFFFFF, pair >> 20))
    return out[:size]


def pool():
    prime = bytearray(b"\x01") * (LIMIT + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(LIMIT) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((LIMIT - p*p) // p + 1)
    core = [5, 7, 13]
    eligible = core + [p for p in range(17, LIMIT + 1)
                       if prime[p] and all((p-1) % r for r in core)]
    text = read("Pool")
    chunks = re.findall(r"^def (chunk\d+) : List Nat := decode (\d+) (.+)$", text, re.M)
    ordered(chunks, "chunk", 134)
    order = unique(r"def primes : List Nat :=\n  ((?:chunk\d+ \+\+\n  )*chunk\d+)", text)
    require(order.split(" ++\n  ") == [r[0] for r in chunks], "Prime list order")
    blocks = [unpack20(int(n), natural(z)) for _, n, z in chunks]
    require(len(eligible) == 34_117 and sum(blocks, []) == eligible, "Prime pool differs")
    return prime, blocks


@cache
def raw_log(p):
    """Bracket p^65536 after 16 exact, outward-rounded squarings."""
    require(1 < p <= LIMIT, f"Invalid logarithm base {p}")
    scale = 1 << 80
    exponent = p.bit_length()-1
    lo = hi = p << (80-exponent)
    for _ in range(16):
        lo, hi = lo*lo >> 80, (hi*hi + scale-1) >> 80
        exponent *= 2
        if lo >= 2*scale:
            lo, hi = lo//2, (hi+1)//2
            exponent += 1
        require(scale <= lo <= hi < 2*scale, f"Ambiguous logarithm for {p}")
    return exponent


def polynomial_credits():
    """Compute each trigger separately, combining repeated credit destinations."""
    tables, coefficients = read("Tables"), read("Heights")
    out = []
    for i, size in enumerate((24_616, 24_614)):
        rows = list(lean_rows(tables, i))
        require(len(rows) == size, f"Wrong number of rules in ws{i}")
        check_bases(rows)
        count = check_taylor(rows, lean_coefficients(coefficients, i), integer)
        credit = defaultdict(int)
        for r, b, q, e, t in rows:
            require(q <= LIMIT and (b or t) and (t or q == e == 0),
                    f"Malformed trigger at {r}")
            lower = raw_log(r) * SCALE
            credit[r] += 2*b * lower
            credit[q] += e*t * lower
        out.append(credit)
        print(f"ws{i}: {size:,} rules, {count:,} Taylor divisibilities and all lower logs.",
              flush=True)
    return out


def product_and_delta(xs):
    """Accumulate the denominator and numerator of sum(1/p) without cancellation."""
    if len(xs) == 1:
        return integer(xs[0]), integer(1)
    mid = len(xs)//2
    a, b = product_and_delta(xs[:mid])
    c, d = product_and_delta(xs[mid:])
    return a*c, b*c + a*d


def euclid(a, b):
    """Certify a block of exact quotients using two bracketing rationals.

    For a proposed quotient q, x -> 1/(x-q) reverses the endpoints.
    When both endpoints have the same floor and positive remainder, the
    quotient is fixed throughout their interval. Apply the composed integer
    matrix to the full pair once. Ambiguous steps use exact division.
    """
    steps = peak = 0
    while b:
        drop = max(0, a.bit_length()-384)
        count = 0
        if drop:
            x, y = int(a >> drop), int(b >> drop)
            lo, ld, hi, hd = x, y+1, x+1, y
            u, v, w, z = 1, 0, 0, 1
            while hd and count < 96:
                q, r = divmod(lo, ld)
                t, s = divmod(hi, hd)
                if q != t or not r or not s:
                    break
                require(1 <= q <= MAX_QUOTIENT, f"Euclidean quotient {q}")
                lo, ld, hi, hd = hd, s, ld, r
                u, v, w, z = w, z, u-q*w, v-q*z
                peak = max(peak, q)
                count += 1
        if count:
            a, b = u*a+v*b, w*a+z*b
            require(a > b > 0, "Invalid Euclidean block")
            steps += count
        else:
            q, r = divmod(a, b)
            require(1 <= q <= MAX_QUOTIENT, f"Euclidean quotient {q}")
            peak = max(peak, int(q))
            a, b = b, r
            steps += 1
        require(steps <= 2**18, "Exceeded the SystemCheck iteration bound")
    require(a == 1, "Euclidean terminal pair differs from (1, 0)")
    return steps, peak


def mixed(tag, prime):
    text = read("Systems")
    pattern = (rf"^def ({tag}\d+) : Row :=\n  ⟨unpack (\d+) (.+),\n"
               r"   (.+),\n   (.+),\n   (\d+), (\d+)⟩$")
    rows = re.findall(pattern, text, re.M)
    ordered(rows, tag, 10)
    names = unique(rf"def {tag}Rows : List Row := \[(.+)\]", text)
    require(names.split(", ") == [row[0] for row in rows], f"{tag} system order")
    balances = defaultdict(int)
    systems = []
    total_bits = total_steps = largest = 0
    for i, (name, n, data, ell, c, j, bits) in enumerate(rows):
        j, bits = int(j), int(bits)
        require(j == 1 << i, f"{name} multiplier")
        xs = unpack20(int(n), natural(data))
        require(len(set(xs)) == len(xs) and all(p <= LIMIT and prime[p] for p in xs),
                f"{name} nonprime or duplicate in the prime-square list")
        modulus, residue = integer(natural(ell)), integer(natural(c))
        g, delta = product_and_delta(xs)
        size = g * modulus
        require(modulus > 0 and gcd(g, modulus) == 1, f"{name} moduli")
        require(residue*delta % g == 1 % g and residue*g % modulus == 1 % modulus,
                f"{name} congruences")
        require((g*size).bit_length() == bits and 0 < residue <= size, f"{name} size")
        count, peak = euclid(size, residue)
        total_steps += count
        largest = max(largest, peak)
        total_bits += j * (bits+32)
        systems.append((modulus, j))
        for p in xs:
            balances[p] += W*j * (2*raw_log(p))
    print(f"{tag}: 10 mixed systems, {total_steps:,} divisions, largest quotient {largest:,}.",
          flush=True)
    return systems, balances, total_bits


def fund(tag, prime, systems, balances):
    text = read("FundingData")
    parts = re.findall(rf"^private def ({tag}Block\d+) : List Pack := unpack (\d+) (.+)$",
                       text, re.M)
    ordered(parts, tag + "Block", BRANCHES[tag][1])
    order = unique(rf"def {tag}Packs : List Pack := \[(.+)\]\.flatten", text)
    require(order.split(", ") == [row[0] for row in parts], f"{tag} pack order")
    last_base = last_power = n_layers = n_shares = 0
    restored = [integer(1) for _ in systems]
    for name, size, data in parts:
        z = natural(data)
        require(int(size) == 128, f"Unexpected size of {name}")
        for _ in range(int(size)):
            r, k, n = z & 0xFFFFF, (z >> 20) & 31, (z >> 25) & 15
            z >>= 29
            require(r <= LIMIT and prime[r] and 1 <= k <= 31, f"{name} invalid layer")
            require(r > last_base or (r == last_base and k < last_power), f"{name} ordering")
            last_base, last_power = r, k
            power = r**k
            available = spent = 0
            for i, (modulus, multiplier) in enumerate(systems):
                if modulus % power == 0:
                    available += W*multiplier
                    restored[i] *= r
            for _ in range(n):
                p, amount = z & 0xFFFFF, (z >> 20) & 0xFFFFFF
                z >>= 44
                require(p <= LIMIT and prime[p] and (p-1) % power == 0 and amount,
                        f"{name} invalid share from {r}^{k} to {p}")
                spent += amount
                balances[p] += amount * raw_log(r)
            require(spent <= available, f"{name} overspent layer {r}^{k}")
            n_layers += 1
            n_shares += n
        require(z == 0, f"Trailing data in {name}")
    require(restored == [m for m, j in systems], f"{tag} predecessor products differ")
    print(f"{tag}: {n_layers:,} predecessor layers, {n_shares:,} funded shares.", flush=True)


def decode_edges(text, graph, vertices, expected):
    packed = re.findall(r"^def (edges\d+) := decodeEdges (\d+) (.+)$", text, re.M)
    ordered(packed, "edges", (expected+255)//256)
    order = unique(r"def ledger : Array Edge := \((.+)\)\.toArray", text)
    require(order.split(" ++ ") == [row[0] for row in packed], f"{graph} edge order")
    incident = defaultdict(list)
    amounts = []
    for name, n, data in packed:
        require(int(n) == min(256, expected-len(amounts)), f"{graph} {name} length")
        z = natural(data)
        for _ in range(int(n)):
            p, q, amount = z & 0xFFFFF, (z >> 20) & 0xFFFFF, (z >> 40) & (2**96-1)
            z >>= 136
            require(p in vertices and q in vertices and p < q and (q-1) % p == 0 and amount,
                    f"{graph} invalid edge {len(amounts)}")
            incident[p].append(len(amounts))
            incident[q].append(len(amounts))
            amounts.append(amount)
        require(z == 0, f"{graph} trailing bits in {name}")
    require(len(amounts) == expected, f"{graph} edge count")
    return incident, amounts


def vertices_of(text, graph, blocks):
    rows = re.findall(r"^def (rows\d+) := decodeRows Giuga\.Pool\.chunk(\d+) (.+)$",
                      text, re.M)
    ordered(rows, "rows", len(blocks))
    order = unique(r"def rows : List Vertex := (.+)", text)
    require(order.split(" ++ ") == [r[0] for r in rows], f"{graph} vertex order")
    for i, (name, chunk, data) in enumerate(rows):
        require(int(chunk) == i, f"{graph} pool chunk for {name}")
        z = natural(data)
        for p in blocks[i]:
            crt = z & (2**64-1)
            gamma0 = ((z >> 64) & (2**48-1))*SCALE
            gamma1 = ((z >> 112) & (2**48-1))*SCALE
            spare = (z >> 160) & (2**96-1)
            n = (z >> 256) & 0xFFFF
            z >>= 272
            ids = []
            for _ in range(n):
                ids.append(z & 0xFFFF)
                z >>= 16
            yield p, crt, gamma0, gamma1, spare, ids
        require(z == 0, f"{graph} trailing bits in {name}")


def check_graph(tag, blocks, balances, poly, height):
    design = unique(rf"def {tag} : Design := ⟨(\d+), (\d+), (\d+), (\d+), (\d+),\n  (\d+)⟩",
                    read("Product"))
    alpha, beta, mu, degree, bits, numerator = map(int, design)
    require(height == bits and degree == (0 if tag == "small" else 10), f"{tag} design")
    coeff = mu + degree*(alpha+beta)
    cost = mu * bits * 65_536 * W + D * (
        alpha*(2_312_805-degree*216_985) + beta*(2_331_733-degree*216_985))
    name = "Graph" + tag.title() + "Data"
    text = read(name)
    pool_set = {p for block in blocks for p in block}
    incident, amounts = decode_edges(text, name, pool_set, BRANCHES[tag][0])
    residual = count = 0
    for p, crt, g0, g1, spare, ids in vertices_of(text, name, blocks):
        # Equality here is stricter than the required credit inequalities.
        require(p != 1 and crt == balances[p], f"{tag} CRT payment at {p}")
        require(g0 == poly[0][p] and g1 == poly[1][p], f"{tag} polynomial payment at {p}")
        require(ids == incident[p], f"{tag} incomplete or duplicate edge list at {p}")
        upper = (raw_log(p)+1)*SCALE
        due = 2*((UNIT+p-1)//p + coeff*upper)
        credited = 2*(alpha*g0 + beta*g1 + 2*mu*crt)
        require(max(0, due-credited) == spare + sum(amounts[i] for i in ids),
                f"{tag} vertex inequality at {p}")
        residual += spare
        count += 1
    require(count == len(pool_set), f"{tag} lost vertices")
    require(2*cost + residual + sum(amounts) == numerator, f"{tag} budget")
    require(LIMIT*(numerator + 2*coeff*117*D) <= 739_991*2*UNIT, f"{tag} tail budget")
    print(f"{tag}: {count:,} full vertex checks, {len(amounts):,} edges, "
          f"exact numerator {numerator} and 117-bit tail budget.", flush=True)


def main():
    prime, blocks = pool()
    poly = polynomial_credits()
    for tag in BRANCHES:
        systems, balances, height = mixed(tag, prime)
        fund(tag, prime, systems, balances)
        check_graph(tag, blocks, balances, poly, height)
    print(f"Checked logarithms at {raw_log.cache_info().currsize:,} distinct bases.")
    print("Both designs passed the independent integer replay.")


if __name__ == "__main__":
    main()
