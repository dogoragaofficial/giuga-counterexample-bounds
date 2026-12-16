"""Integer certificate for the proposed 8146 bound. Use Python 3.9+ without -O.
No downloads, packages, reference files, or input data are needed.
"""
from itertools import combinations
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks are active.")
T, L, Y = 321053, 10**12, 10**8
sieve = bytearray([1]) * (T + 1)
sieve[0:2] = bytes(2)
for p in range(2, isqrt(T) + 1):
    if sieve[p]:
        sieve[p*p::p] = bytes((T - p*p)//p + 1)
primes = [p for p in range(3, T + 1, 2) if sieve[p]]
assert primes[:5] == [3, 5, 7, 11, 13]
w = {p: (L*T + p - 1)//p - L for p in primes}

# All odd-prime prefixes through 13 except (5,7,13).
# Each edge withdraws f from both endpoints. At most one endpoint
# can occur, so the sum of all initial weights can be reduced by f.
other = []
for j in range(6):
    for S in combinations(primes[:5], j):
        if any((q-1) % p == 0 for p, q in combinations(S, 2)):
            continue
        if S == (5, 7, 13):
            continue
        W = [q for q in primes[5:] if all((q-1) % p for p in S)]
        a = {q: w[q] for q in W}
        bound = sum(w[p] for p in S) + sum(a.values())
        for p in reversed(W):
            for q in reversed(range(2*p+1, T+1, 2*p)):
                if q in a:
                    f = min(a[p], a[q])
                    a[p] -= f
                    a[q] -= f
                    bound -= f
        other.append((bound, S))
        assert bound < (T-17012)*L
assert len(other) == 14
print("Other prefixes:", len(other), "maximum (scaled weight, prefix):", max(other))

# Greedy normal reference set starting at 5. All remaining eligible
# primes are covered by earlier greedy divisors of their predecessors.
G = []
blocked = set()
for p in primes[1:]:
    if p not in blocked:
        G.append(p)
        blocked.update(range(2*p+1, T+1, 2*p))
assert G[:5] == [5, 7, 13, 17, 19] and G[-1] == T and len(G) == 8135
D = sum(w[p] for p in G) - (T-len(G))*L
assert 0 < D < 295*L//1000
print("Greedy count, last prime, scaled surplus:", len(G), G[-1], D)
eligible = [q for q in primes[5:] if all((q-1) % p for p in G[:3])]
a = {q: w[q] for q in eligible}
outside = set(eligible).difference(G)
for p in sorted(G[3:], key=lambda p: (p == 23, p)):
    for q in range(2*p+1, T+1, 2*p):
        if q in outside:
            f = min(a[p], a[q])
            a[p] -= f
            a[q] -= f
assert all(a[q] == 0 for q in outside)
slacks = sorted(a[p] for p in G[3:])
assert min(slacks) >= 0
assert sum(slacks) == sum(w[p] for p in G[3:]) - sum(w[p] for p in outside)
print("Covered nongreedy vertices:", len(outside))
print("t, excluded s threshold, sum of smallest slacks, scaled cost floor, z0, zt, final exponent")
assert 1000*(Y-T) > 996*Y and 4*996 > 3295
for t, cap in enumerate((225, 190, 150, 70)):
    loss = sum(slacks[:cap])
    cost = loss + t*996*L//1000
    assert cost > 3295*L//1000
    # V < 10^(6 cap). At most s+3 small additions, each <= 10^8.
    z0 = z = 14*cap + 24
    for _ in range(t):
        z = 3*z + 8
    # g <= 10^7 V^2 Z_t would be needed. Exclude it.
    final = 7 + 12*cap + z
    assert final < 40732
    print(t, cap, loss, cost, z0, z, final)

g = prod(G)
delta = sum(g//p for p in G) - g
assert 10**40732 < g < 10**40733 and 0 < delta < g
a, b = g, delta
largest = length = 0
while b:
    quotient, r = divmod(a, b)
    largest = max(largest, quotient)
    a, b = b, r
    length += 1
assert a == 1 and 4*(largest+1) < 10**7
print("Digits of g, Euclidean divisions, largest quotient:", 40733, length, largest)
print("All finite checks passed.")
