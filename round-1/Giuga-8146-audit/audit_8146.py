"""Independent integer audit of the two Giuga certificates. Python 3.11, no input.

Run with python3.11 -B audit_8146.py. The optional last calculation exploits
2 | lambda(H), so each missing prime contributes at most (p-1)/2 to D.
This script checks finite arithmetic. The deductions for arbitrary support
sets, continued-fraction estimates and modular conditions require the proof.
"""
from bisect import bisect_left
from itertools import accumulate
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Assertions must be enabled")

T, scale, limit, Y = 321053, 10**12, 368000, 10**8
core = {5, 7, 13}


def prime(x):
    # Called only on odd x >= 3. No sieve or table of primes.
    for r in range(3, isqrt(x) + 1, 2):
        if x % r == 0:
            return False
    return True


def prime_powers(x):
    factors = {}
    r = 2
    while r * r <= x:
        if x % r == 0:
            factors[r] = 1
            while x % r == 0:
                factors[r] *= r
                x //= r
        r = 3 if r == 2 else r + 2
    if x > 1:
        factors[x] = x
    return factors


# Directly factor each q-1 to get all possible incompatible smaller primes.
P = [q for q in range(3, limit+1, 2) if prime(q)]
pp = {q: prime_powers(q-1) for q in P}
parents = {q: set(pp[q]) - {2} for q in P}
seen, F, Fset = set(), [], set()
for q in P:
    assert prod(pp[q].values()) == q-1 and parents[q] <= seen
    seen.add(q)
    if q != 3 and not parents[q] & Fset:
        F.append(q)
        Fset.add(q)
G = [p for p in F if p <= T]
assert G[:3] == [5, 7, 13] and G[-1] == T and len(G) == 8135
assert not any(parents[q] & Fset for q in F)
print("Odd primes through 368000:", len(P), "   |G|:", len(G), "   max G:", G[-1])


def weights(B):
    w = {q: -((q-B)*scale // q) for q in P if q <= B}
    for q, x in w.items():
        assert 0 <= q*x-(B-q)*scale < q
    return w


def prices(w, edges):
    # Keep an explicit list of payments, then check all incident weights.
    spent = dict.fromkeys(w, 0)
    ledger = []
    for p, q in edges:
        f = min(w[p]-spent[p], w[q]-spent[q])
        if f:
            assert f > 0 and p < q and q % p == 1
            ledger.append((p, q, f))
            spent[p] += f
            spent[q] += f
    residual = w.copy()
    for p, q, f in ledger:
        residual[p] -= f
        residual[q] -= f
    assert min(residual.values()) >= 0
    paid = sum(f for _, _, f in ledger)
    assert sum(residual.values()) + 2*paid == sum(w.values())
    return residual, paid


W = weights(T)
small = [p for p in W if p <= 13]
assert small == [3, 5, 7, 11, 13]
other = []
for mask in range(1 << len(small)):
    S = {p for j, p in enumerate(small) if (mask >> j) & 1}
    if S == core or any(parents[q] & S for q in S):
        continue
    tail = {q: W[q] for q in W if q > 13 and not parents[q] & S}
    E = sorted(((p, q) for q in tail for p in parents[q] if p in tail), reverse=True)
    rem, paid = prices(tail, E)
    ub = sum(W[p] for p in S) + sum(rem.values()) + paid
    assert ub < (T-17012)*scale < (T-8273)*scale
    other.append((ub, tuple(sorted(S))))
assert len(other) == 14 and max(other) == (304040100572397187, (5, 7))
print("Other prefixes:", len(other), "  maximum:", max(other))


def cover(B):
    w = weights(B)
    retained = {p for p in F if p <= B}
    outside = {q for q in w if q > 13 and not parents[q] & core} - retained
    E = [(p, q) for q in outside for p in parents[q] & retained]
    assert all(p > 13 for p, q in E)
    E.sort(key=lambda e: (e[0] == 23, e[0], e[1]))
    rem, paid = prices(w, E)
    assert paid == sum(w[q] for q in outside)
    assert all(rem[q] == 0 for q in outside)
    assert set(G) <= retained
    print("B, retained, outside, unpaid:", B, len(retained), len(outside),
          sum(rem[q] for q in outside))
    return sum(w[p] for p in retained), sorted(rem[p] for p in G if p not in core)


base, slack = cover(T)
assert base-(T-8135)*scale == 294888153685
assert base < (2*T-8273)*scale and base < (T-8134)*scale
assert [k for k in range(8135, 8146) if k % 8 == 2] == [8138]
assert max(k for k in range(8135, 8274) if k % 8 == 2) == 8266
penalty = 996*scale//1000
assert (Y-T)*scale > penalty*Y
budget = base-(T-8138)*scale
assert budget < 4*penalty
for t, cap in enumerate([225, 190, 150, 70]):
    loss = sum(slack[:cap])
    assert loss + t*penalty > budget
    z = 14*cap + 24
    for _ in range(t):
        assert z < 40732
        z = 3*z + 8
    assert z < 40732 and 7+12*cap+z < 40732
    print("t, cap, loss, z(t), final:", t, cap, loss, z, 7+12*cap+z)


# Product and formal derivative by a balanced product rule. No sum of g//p.
def mul_deriv(a, b):
    x, dx = a
    y, dy = b
    return x*y, x*dy+y*dx


def reduce_pairs(entries, combine):
    while len(entries) > 1:
        entries = [combine(x, y) for x, y in zip(entries[::2], entries[1::2])] + (
            entries[-1:] if len(entries) % 2 else [])
    return entries[0]


def matmul(u, v):
    a, b, c, d = u
    e, f, h, k = v
    return a*e+b*h, a*f+b*k, c*e+d*h, c*f+d*k


def check_cf(num, den, C):
    assert 0 < num < den
    x, y, quotients = den, num, []
    while y:
        a = x // y
        quotients.append(a)
        x, y = y, x-a*y
    assert x == 1 and min(quotients) >= 1 and quotients[-1] >= 2
    # Reconstruct den/num as a product of exact unimodular matrices.
    h, u, b, v = reduce_pairs([(a, 1, 1, 0) for a in quotients], matmul)
    assert (h, b) == (den, num) and abs(h*v-u*b) == 1
    assert 4*(max(quotients)+1) < C
    return len(quotients), max(quotients)


g, derivative = reduce_pairs([(p, 1) for p in G], mul_deriv)
delta = derivative - g
assert 10**40732 < g < 10**40733 and gcd(g, delta) == 1
powers = {}
for p in G:
    for r, u in pp[p].items():
        powers[r] = max(powers.get(r, 1), u)
lam = prod(powers.values())
assert 10**14175 < lam < 10**14176 and gcd(g, lam) == 1
N = g*lam
# Use the two CRT projection terms separately.
c = (lam*pow(lam*delta, -1, g) + g*pow(g*g, -1, lam)) % N
assert (c*delta-1) % g == 0 and (c*g-1) % lam == 0
first, second = check_cf(delta, g, 10**7), check_cf(c, N, 10**6)
assert first == (78844, 1088728) and second == (106292, 54225)
print("CF lengths and maxima for delta/g, c/N:", first, second)
assert 12*penalty > base-(T-8146)*scale
assert 40733+8*292+11*3900 == 85969 < 86300

for B, K, cap, e in [(334000, 8146, 282, 86300), (368000, 8266, 910, 65500)]:
    value, slacks = cover(B)
    available = value-(B-K)*scale
    loss = sum(slacks[:cap])
    assert available < loss
    Wmax = T**(cap-1)
    assert Wmax**3 < N and 10**(e+6)*Wmax**6 < g*N
    print("K, excluded s, available, loss, e:", K, cap, available, loss, e)
    # Optional sharpening, independent of the original claims.
    # Each new predecessor added to lambda(H) increases the lcm by at most
    # (p-1)/2 as it and lambda(H) are even. The product of p^6/4 for
    # the s largest members of G increases with s, including s = 0.
    total = max_s = 0
    for a in slacks:
        if total+a >= available:
            break
        total += a
        max_s += 1
    assert 0 < max_s < cap
    vbound = prod(G[-max_s:])
    den = 10**6*vbound**6
    num = g*N * 4**max_s
    lo, hi = e, 100000
    while lo+1 < hi:
        mid = (lo+hi)//2
        if 10**mid * den < num:
            lo = mid
        else:
            hi = mid
    assert 10**lo * den < num <= 10**hi * den
    assert (max_s, lo) == {8146: (280, 86566), 8266: (903, 66501)}[K]
    print("Optional: max s, costs at s and s+1, exponent:",
          max_s, total, total+slacks[max_s], lo)
    # Keep t in the two omission budgets. Test P(n) <= 10**j by
    # substituting the resulting largest possible s for each t.
    j = {8146: 4762, 8266: 332}[K]
    h = K-len(G)
    first_budget = base-(T-K)*scale
    assert (Y-B)*scale > Y*penalty and first_budget <= (h+1)*penalty
    costs_T, costs_B = list(accumulate(slack)), list(accumulate(slacks))
    for t in range(h+1):
        x, y = first_budget-t*penalty, available-t*penalty
        assert x > 0 and y > 0
        r = min(bisect_left(costs_T, x), bisect_left(costs_B, y))
        assert 0 <= r <= max_s
        assert costs_T[r] >= x or costs_B[r] >= y
        Vmax = prod(G[len(G)-r:])
        # U > N*4**s/(10**6 V**5), U <= Y**(s+h-t)*10**(j*t).
        assert N*4**r > 10**(6+j*t)*Vmax**5*Y**(r+h-t)
    print("Optional: K ceiling, t checked from 0 to, P(n) exponent:", K, h, j)
print("Independent arithmetic checks passed.")
