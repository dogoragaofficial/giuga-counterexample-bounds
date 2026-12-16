"""Independent integer replay of the 390 quotient discounts in Appendix C.1.

Use CPython 3.11 with assertions enabled. Pass the GiugaLean source folder.
This does not import the Lean generators, read their intermediate arrays, or
run the original C# code. Its candidate enumeration solves the lifted residue
conditions by CRT and its square tests use Euler's criterion.
"""
from pathlib import Path
from math import gcd, prod, isqrt
import re, sys, time
from itertools import product

D=(5,7,13,17,19)
M=prod(D)
S=10**12
N=10**9
H=1_600_000
K=31_250
assert M==146965

def fee(p): return (S-1)//p+1
def price(p): return max(0,fee(p)-K*(p.bit_length()-1))

def stars():
    prime=bytearray(b'\x01')*H
    for p in range(2,isqrt(H-1)+1):
        if prime[p]:
            prime[p*p::p]=bytes((H-1-p*p)//p+1)
    pool={p for p in range(23,H,2) if prime[p] and gcd(p-1,M)==1}
    unused=pool.copy()
    cents=[]
    for p in sorted(pool):
        if p not in unused: continue
        unused.remove(p)
        d=price(p)
        for q in range(1+2*p,H,2*p):
            if q in unused and price(q)<=d:
                d-=price(q)
                unused.remove(q)
        cents.append((p,d))
    assert not unused and (len(pool),len(cents))==(61560,36441)
    total=sum(price(p) for p,d in cents)
    assert total==486292112175
    fixed=sum(fee(p) for p in D)+782975*K+1000
    assert fixed==555703297892 and (10**235699).bit_length()==782976
    gap=total+fixed-S
    assert gap==41995410067
    print(f'Compatible primes {len(pool)}, centers {len(cents)}, leaves {len(pool)-len(cents)}')
    print(f'Center cost {total}, fixed cost {fixed}, excess {gap}')
    return sorted(((p,d) for p,d in cents if p<16000),key=lambda pair:-pair[1])[:390],gap

def allowed(r):
    # For residue 4 we test the exceptional lift separately.
    return bytes(pow(a*(a-4),(r-1)//2,r)==1 for a in range(r))

def progressions():
    # Build a disjoint list of residue classes modulo the 5 core primes,
    # then replace each condition j = 4 mod r by j = 4-8r mod r^2.
    # A tuple fixes five pairwise coprime moduli and hence one progression.
    parts=[]
    for r in D:
        good=allowed(r)
        parts.append([(a,r) for a in range(1,r) if good[a]]+[((4-8*r)%(r*r),r*r)])
    assert prod(map(len,parts))==2592
    for item in product(*parts):
        mod=prod(m for _,m in item)
        rem=sum(a*(mod//m)*pow(mod//m,-1,m) for a,m in item)%mod
        assert rem>0 and all(rem%m==a for a,m in item)
        yield range(rem,N+1,mod)

def scan(path):
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    terms,gap=stars()
    text=(path/'AppendixCScanData.lean').read_text(encoding='utf8')
    data=[tuple(map(int,m)) for m in re.findall(r'\((\d+),\s*(\d+)\)',text.split('def solo : Discounts := [')[1].split(']')[0])]
    assert len(terms)==390 and data==terms
    tests=[(p,d,allowed(p)) for p,d in terms]
    grid=list(progressions())
    assert len(grid)==2592
    assert sum(map(len,grid))==5049305
    cursor=0
    touched=0
    max_count=0
    hardest=0
    slack=S
    critical=0
    first=N
    unresolved=0
    for rows in grid:
        for j in rows:
            cursor+=1
            if j<first:first=j
            need=gap
            k=0
            for p,d,good in tests:
                k+=1
                a=j%p
                if good[a] or (a==4 and (j-4+8*p)%(p*p)==0):continue
                need-=d
                if need<0:break
            if need>=0:
                unresolved+=1
                if unresolved<4:print('Not excluded:',j)
            touched+=k
            if k>max_count:max_count=k;hardest=j
            if -need<slack:slack=-need;critical=j
    print(f'390 ordered discounts match Lean. {len(grid)} CRT progressions, {cursor} values, first {first}')
    print(f'Individual center tests {touched}, maximum prefix {max_count} at j={hardest}')
    print(f'Minimum excess saving at first sufficient prefix {slack} at j={critical}')
    print(f'Unresolved {unresolved}')
    assert cursor==5049305 and first==157 and max_count<=390 and slack>0 and unresolved==0
    print('All permitted quotients at most one billion are excluded by the center discounts.')

if __name__=='__main__': scan(Path(sys.argv[1]))