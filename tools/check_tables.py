#!/usr/bin/env python3
"""Compare the bundled Grau Ribas and Sánchez Galán data with the Lean tables.

Run with Python 3.10+ and no network. Use --taylor for the large integer
checks (optional gmpy2 accelerates them). This reads data, never runs the
bundled verifier, and does not check the external archive or rebuild Lean.
See SOURCES.md for attribution, licensing and the original data source.
"""

import argparse
import ast
import base64
import io
from math import comb, isqrt, prod
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "GiugaLean"
CUTOFF = 740_000
POLYNOMIALS = ("polynomial_00.hex", "size_rebalanced_01.hex")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    source = ROOT / "round-1" / "Giuga-740000" / "verify_740000.py"
    field, = [node.value for node in ast.parse(source.read_bytes()).body
              if isinstance(node, ast.Assign) and len(node.targets) == 1
              and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "EMBEDDED"]
    require(isinstance(field, ast.Constant) and isinstance(field.value, bytes),
            "Expected one literal byte string")
    blob = base64.b64decode(b"".join(field.value.split()), validate=True)
    with zipfile.ZipFile(io.BytesIO(blob)) as archive:
        for name in (*POLYNOMIALS, "rules_00.txt", "rules_01.txt"):
            require(archive.namelist().count(name) == 1, f"Missing or duplicate {name}")
            require(archive.getinfo(name).file_size <= 4_000_000, f"Oversized {name}")
        return [(archive.read(name), archive.read(f"rules_0{i}.txt"))
                for i, name in enumerate(POLYNOMIALS)]


def natural(text):
    """Parse only hex leaves and the generated ((high <<< bits) + low) grammar."""
    integer = re.compile(r"0x[0-9a-f]+")
    shift = re.compile(r" <<< ([0-9]{1,7})\) \+ ")

    def parse(pos, depth):
        require(depth <= 12, "Invalid coefficient depth")
        leaf = integer.match(text, pos)
        if leaf:
            return int(leaf[0], 16), leaf.end()
        require(text.startswith("((", pos), "Expected a split coefficient")
        high, pos = parse(pos + 2, depth + 1)
        token = shift.match(text, pos)
        require(token and int(token[1]) <= 2_500_000, "Invalid coefficient shift")
        low, pos = parse(token.end(), depth + 1)
        require(text.startswith(")", pos), "Unclosed coefficient")
        return (high << int(token[1])) + low, pos + 1

    value, end = parse(0, 0)
    require(end == len(text), "Trailing data in coefficient")
    return value


def lean_coefficients(text, i):
    declarations = re.findall(rf"^private def (a{i}_\d+) : Int := (-?)Int.ofNat (.+)$", text, re.M)
    names, = re.findall(rf"^def F{i} : List Int := \[(.+)\]$", text, re.M)
    order = names.split(", ")
    require(len(declarations) == len(set(order)) == len(order) == 11, f"F{i} length")
    values = {name: (-1 if sign else 1) * natural(expr) for name, sign, expr in declarations}
    return [values[name] for name in order]


def selected_rows(data):
    for line in data.splitlines():
        r, b, q, e, t = map(int, line.split())
        # A rule has two triggers. A disabled second trigger loses q and e.
        if r > CUTOFF:
            b = 0
        if q > CUTOFF:
            t = 0
        if b or t:
            yield (r, b, q, e, t) if t else (r, b, 0, 0, 0)


def lean_rows(text, i):
    pattern = rf"^private def (chunk{i}_\d+) : List Rule := decode (\d+) (0x[0-9a-f]+)$"
    chunks = re.findall(pattern, text, re.M)
    names, = re.findall(rf"^def ws{i} : List Rule := \[(.+)\]\.flatten$", text, re.M)
    order = names.split(", ")
    require(len(chunks) == len(set(order)) == len(order), f"ws{i} chunk count")
    packed = {name: (int(size), int(bits, 16)) for name, size, bits in chunks}
    for name in order:
        size, bits = packed[name]
        require(1 <= size <= 256, f"Invalid size of {name}")
        for _ in range(size):
            bits, row = divmod(bits, 1 << 56)
            fields = []
            for width in (20, 4, 20, 5, 4):
                row, field = divmod(row, 1 << width)
                fields.append(field)
            require(row == 0, f"Nonzero padding in {name}")
            yield tuple(fields)
        require(bits == 0, f"Trailing bits in {name}")


def check_bases(rows):
    # Distinct primes are pairwise coprime. Check this stronger property by
    # the sieve of Eratosthenes, independently of Lean's running-product gcd.
    prime = bytearray(b"\x01") * (CUTOFF + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(CUTOFF) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((CUTOFF - p*p) // p + 1)
    seen = set()
    for r, b, q, e, t in rows:
        require(2 <= r <= CUTOFF and prime[r] and r not in seen, f"Invalid or repeated base {r}")
        seen.add(r)
        if t:
            require(r < q and e > 0 and (q - 1) % r**e == 0, f"Bad predecessor at base {r}")


def taylor(coeff, center, step, k, base):
    # Coefficient of Z^j in F(center + Z), by the binomial theorem.
    for j in range(k):
        value = sum(comb(a, j) * coeff[a] * center**(a - j) for a in range(j, len(coeff)))
        require(value % step**(k - j) == 0, f"Taylor test failed at base {base}, power {j}")


def check_taylor(rows, coeff, integer):
    # Each row needs only the largest of the two powers of its base.
    # A product tree reduces the large coefficients in batches. The
    # product at each parent is divisible by both child moduli.
    levels = [[integer(r)**max(2*b, e*t) for r, b, q, e, t in rows]]
    while len(levels[-1]) > 1:
        lower = levels[-1]
        levels.append([prod(lower[k:k+2]) for k in range(0, len(lower), 2)])

    def descend(level, index, values):
        if level:
            for child in (2*index, 2*index + 1):
                if child < len(levels[level-1]):
                    modulus = levels[level-1][child]
                    descend(level-1, child, [v % modulus for v in values])
            return
        values = list(map(int, values))
        r, b, q, e, t = rows[index]
        taylor(values, r, r*r, b, r)
        taylor(values, 1, r**e, t, r)

    descend(len(levels)-1, 0, list(map(integer, coeff)))
    return sum(b + t for r, b, q, e, t in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--taylor", action="store_true", help="check all shifted coefficients")
    args = parser.parse_args()
    if args.taylor:
        try:
            from gmpy2 import mpz as integer
        except ImportError:
            integer = int
            print("Using Python integers. The optional gmpy2 package speeds up this step.")
    heights = (LEAN / "Heights.lean").read_text(encoding="utf-8")
    tables = (LEAN / "Tables.lean").read_text(encoding="utf-8")
    for i, (poly, data) in enumerate(inputs()):
        coeff = [int(c, 16) for c in poly.split()]
        require(coeff == lean_coefficients(heights, i), f"F{i} coefficients differ")
        rows = list(selected_rows(data))
        require(len(rows) == (24616, 24614)[i], f"ws{i} retained count")
        for j, (original, lean) in enumerate(zip(rows, lean_rows(tables, i), strict=True), 1):
            require(original == lean, f"ws{i} row {j} differs")
        check_bases(rows)
        print(f"F{i} and ws{i} match. 11 coefficients, {len(rows):,} ordered rows, "
              "distinct prime bases and valid predecessor tests.", flush=True)
        if args.taylor:
            count = check_taylor(rows, coeff, integer)
            print(f"F{i} passed {count:,} Taylor divisibility tests.")
    print("No checks of log weights, graph credits, external archives or Lean builds.")


if __name__ == "__main__":
    main()
