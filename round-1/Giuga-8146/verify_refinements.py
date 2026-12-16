"""Second check of the sharpened size and largest-prime implications.
Run next to verify_size.py and verify_8146.py, with assertions enabled.
"""
from math import gcd, prod, isqrt
from verify_size import G, N, g, T, L
from verify_8146 import Y, slacks, D

def losses(B):
    # Sieve primes and remove from the growing list the incompatible primes.
    marks = [True]*(B+1)
    for i in range(2, isqrt(B)+1):
        if marks[i]:
            for j in range(i*i, B+1, i):
                marks[j] = False
    tail = [p for p in range(17,B+1,2) if marks[p] and gcd(p-1,455)==1]
    pool = set(tail)
    retained = [5,7,13]
    for p in tail:
        if p in pool:
            retained.append(p)
            pool.difference_update(range(1+2*p,B+1,2*p))
    assert retained[:len(G)] == G
    weight = {p: (L*(B-p)+p-1)//p for p in retained[:3]+tail}
    available = sum(weight[p] for p in retained)
    optional = retained[3:]
    optional.remove(23)
    optional.append(23)
    for p in optional:
        for q in range(1+2*p,B+1,2*p):
            if q in weight:
                assert q not in pool
                amount = min(weight[p],weight[q])
                weight[p] -= amount
                weight[q] -= amount
    assert all(weight[p]==0 for p in tail if p not in pool)
    return available, sorted(weight[p] for p in G[3:])

for B,K,max_s,e,j in [(334000,8146,280,86566,4762),(368000,8266,903,66501,332)]:
    value,other = losses(B)
    h = K-len(G)
    reserve = value - (B-K)*L
    assert sum(other[:max_s]) < reserve <= sum(other[:max_s+1])
    assert (h+1)*996*L//1000 >= h*L + D and 1000*B < 4*Y
    # Compare both sides for every feasible omission count. For fixed s,
    # use the largest t allowed by either budget, since j > 8.
    loss0 = loss1 = 0
    V = 1
    rows = 0
    for s in range(max_s+1):
        if s:
            loss0 += slacks[s-1]
            loss1 += other[s-1]
            V *= G[-s]
        rest = min(h*L+D-loss0, reserve-loss1)
        if rest <= 0:
            continue
        t = min(h, (rest-1)//(996*L//1000))
        assert t>=0 and V**3 < N and j>8
        assert g*N*4**s > 10**(e+6) * V**6
        assert N*4**s > 10**(6+j*t+8*(s+h-t)) * V**5
        rows += 1
    print("K ceiling, tested s values, n exponent, P exponent:", K, rows, e, j)
print("All sharpened implications passed.")
