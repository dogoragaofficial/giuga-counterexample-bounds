"""Replay the second proof's small integer checks. No Lean or downloads needed.

The graph numerators are inputs from the first calculation. This script checks
the new deductions from them, not the underlying graph or the formal proofs.
"""
import ast
import base64
import io
import re
import zipfile
from math import comb, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "round-1" / "Giuga-740000"
SCALE, LIMIT = 10**12, 740000


def check(ok, label):
    if not ok:
        raise ValueError(label)


def primes(n):
    flags = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(3, n + 1, 2) if flags[p]]


def count_cut(ps):
    # Build the greedy reference set, then fund the outside primes in order.
    top, blocked, ref = 321053, set(), []
    for p in ps:
        if 5 <= p <= top and p not in blocked:
            ref.append(p)
            blocked.update(range(2*p + 1, top + 1, 2*p))
    check(len(ref) == 8135 and prod(ref) > 10**40732, "reference set")
    w = {p: (top*SCALE + p-1)//p - SCALE for p in ps if p <= top}
    capacity = sum(w[p] for p in ref)
    outside = {p for p in w if p > 13 and all((p-1) % q for q in (5, 7, 13))} - set(ref)
    for p in sorted(ref[3:], key=lambda p: (p == 23, p)):
        for q in range(2*p + 1, top + 1, 2*p):
            if q in outside:
                payment = min(w[p], w[q])
                w[p] -= payment
                w[q] -= payment
    check(all(w[q] == 0 for q in outside), "unfunded outside prime")
    price = sorted(w[p] for p in ref[3:])[69]
    gap = sum(max(0, price - w[p]) for p in ref)
    check((capacity, price, gap) == (312918294888153685, 8607879666, 288353282935), "cut inputs")
    budget = capacity + gap - (top - 8138)*SCALE
    penalty = 996000000000
    check(budget == 3583241436620 and 115*price <= penalty, "linear cut")
    caps = [(budget-1)//price - 115*t for t in range(4)]
    check(caps == [416, 301, 186, 71] and caps[-1] < 115, "omission limits")
    exponents = [7 + 12*s + (14*s + 28)*3**t for t, s in enumerate(caps)]
    check(max(exponents) == 28453 < 40732, "product exponents")
    print("Omission limits", caps, "product exponents", exponents)


def windows(ps):
    above = [p for p in ps if p > LIMIT]
    trial = prod(range(3, 864, 2))
    survivors = [p for p in range(LIMIT + 1, 746231, 2) if gcd(p, trial) == 1]
    check(len(survivors) == 433 and above == survivors + [746231], "wide interval")
    six = [p for p in above if p < 740189 and all((p-1) % q for q in (5, 7, 13))]
    check(six == [740023, 740053, 740059, 740087, 740099, 740123], "short interval")
    check(prod(six).bit_length() == 117, "six-prime product")
    print("Compatible primes", six, "product", prod(six), "(117 bits)")
    print("433 primes in (740000, 746231). The 434th is", above[-1])


def star_budgets(ps):
    cases = [((3,), ()), ((5,), (3, 7)), ((5, 7), (3, 13)),
             ((7,), (3, 5, 11)), ((7, 11), (3, 5)), ((), (3, 5, 7))]
    fees = {p: (SCALE+p-1)//p for p in ps if p <= LIMIT}
    budgets = []
    for i, (yes, no) in enumerate(cases):
        left = {p: f for p, f in fees.items() if p not in yes + no
                and all((p-1) % q and (q-1) % p for q in yes)}
        cost = sum(fees[p] for p in yes)
        for p in left:
            if left[p]:
                cost += fees[p]
                for q in range(2*p+1, LIMIT+1, 2*p):
                    if 0 < left.get(q, 0) <= left[p]:
                        left[p] -= left[q]
                        left[q] = 0
        text = (HERE / f"Other{i}.lean").read_text(encoding="utf-8")
        check(f"theorem certified : Good mask {cost} :=" in text, f"star case {i}")
        budgets.append(cost)
    check(max(budgets) == 999413908787 and LIMIT*max(budgets) <= 739567*SCALE, "star cap")
    print("Star budgets", budgets, "require at least", LIMIT - 739567 + 1, "tail primes")


def graph_budgets():
    design = (HERE / "Product.lean").read_text(encoding="utf-8")
    recorded = (DATA / "expected.txt").read_text(encoding="utf-8")
    scale = 65536 * 1023 * 10000
    denominator = 2 * 10**16 * scale
    for name in ("small", "high"):
        fields = re.search(rf"def {name} : Design := ⟨([^⟩]+)⟩", design)
        check(fields, f"missing {name} design")
        a, b, mu, degree, _, numerator = map(int, fields[1].split(","))
        check(f"740000 {numerator} {denominator}" in recorded, f"{name} numerator")
        charged = numerator + 2*(mu + degree*(a+b))*117*scale
        check(LIMIT*charged <= 739991*denominator, f"{name} graph budget")
        print(name, "graph requires at least", LIMIT*(denominator-charged)//denominator + 1, "tail primes")


def root_checks():
    # Read the original coefficients as data, without executing the verifier.
    tree = ast.parse((DATA / "verify_740000.py").read_bytes())
    blob, = [ast.literal_eval(node.value) for node in tree.body if isinstance(node, ast.Assign)
             and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "EMBEDDED"]
    source = (HERE / "SecondRoots.lean").read_text(encoding="utf-8")
    with zipfile.ZipFile(io.BytesIO(base64.b64decode(blob))) as archive:
        for index, p, name in [("₀", 61, "polynomial_00.hex"), ("₁", 127, "size_rebalanced_01.hex")]:
            r = [int(c, 16) % p**11 for c in archive.read(name).split()]
            check(len(r) == 11, f"degree of {name}")
            # Binomial expansion of R(1+pX), in increasing order of degree.
            shift = [p**j * sum(comb(i, j)*r[i] for i in range(j, 11)) for j in range(11)]
            check(all(c % p**10 == 0 for c in shift), f"cancellation for {name}")
            d = [c // p**10 for c in shift]
            for tag, coeff, expected in [("r", r, [1]), ("d", d, [])]:
                match = re.search(rf"private def {tag}{index} : List Int :=\s*(\[[^]]+\])", source)
                check(match and ast.literal_eval(match[1]) == coeff, f"coefficients of {tag}{index}")
                roots = [x for x in range(p) if sum(c*x**j for j, c in enumerate(coeff)) % p == 0]
                check(roots == expected, f"roots of {tag}{index}")
            print(name, "only root 1 modulo", p, "and no lift modulo", p**11)


if __name__ == "__main__":
    odd = primes(746231)
    count_cut(odd)
    windows(odd)
    star_budgets(odd)
    graph_budgets()
    root_checks()
