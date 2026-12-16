"""Optional size and factor-count refinements. Run beside verify_8146.py."""
from math import gcd, lcm, isqrt
from verify_8146 import G, g, delta, T, L

lam = lcm(*(p-1 for p in G))
assert gcd(g, lam) == 1 and 10**14175 < lam < 10**14176
c0, c1 = pow(delta, -1, g), pow(g, -1, lam)
c = c0 + g*((c1*(c1-c0)) % lam)
N = g*lam
assert 0 < c < N and c*delta % g == c*g % lam == 1
a, b = N, c
length = largest = 0
while b:
    q, r = divmod(a, b)
    largest = max(largest, q)
    length += 1
    a, b = b, r
assert a == 1 and 4*(largest+1) < 10**6
print("Digits of lambda(g), CRT divisions, largest quotient:", 14176, length, largest)
for B, K, cap, exponent in ((334000, 8146, 282, 86300), (368000, 8266, 910, 65500)):
    # Extend the greedy set to B, but count losses only on the original G.
    good = bytearray([1])*(B+1)
    for p in range(2, isqrt(B)+1):
        if good[p]:
            good[p*p::p] = bytes((B-p*p)//p+1)
    P = [p for p in range(5, B+1, 2) if good[p]]
    F = []
    for p in P:
        if good[p]:
            F.append(p)
            good[2*p+1::p] = bytes((B-1)//p-1)
    assert F[:len(G)] == G
    w = {p: (L*B+p-1)//p-L for p in P}
    base = sum(w[p] for p in F)
    out = {q for q in P if q>13 and all((q-1)%p for p in G[:3])}.difference(F)
    for p in sorted(F[3:], key=lambda p: (p == 23, p)):
        for q in range(2*p+1, B+1, 2*p):
            if q in out:
                charge = min(w[p], w[q])
                w[p] -= charge
                w[q] -= charge
    assert all(w[q] == 0 for q in out)
    loss = sum(sorted(w[p] for p in G[3:])[:cap])
    excess = base - (B-K)*L
    assert loss > excess
    W = T**(cap-1)
    assert W**3 < N
    assert g*g*lam > 10**(exponent+6)*W**6
    print("B, K, cap, excess, loss, exponent:", B, K, cap, excess, loss, exponent)
# When K = 8146, there are s+11 additions, s <= 281. There are at most
# 11 primes above 10^8 by the original weight bound.
assert 12*996 > 11295
assert 40733 + 8*(281+11) + 3900*11 < 86300
print("Additional finite checks passed.")
