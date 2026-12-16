"""Independent arithmetic cross-checks for the quadratic Giuga argument.

Python 3.11, standard library. The submitted checked C# program is still
needed for the two full graph scans. This script checks both core counts,
the reported two most marginal stops, and the interval argument.
"""
from array import array
from fractions import Fraction
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Enable assertions")
B, K, H = 10**12, 785664, 1600000
core = (5,7,13,17,19)
C = prod(core)
assert C == 146965

def recip(r):
    return -(-B//r)

def square(a,r):
    return pow(a,(r-1)//2,r) == 1

def good(x,r,mode):
    if mode=='t':
        if (x-4)%r==0:
            return (x+8*r-4)%(r*r)==0
        return square(x*(x-4),r)
    if x%r==0:
        return square(-2*(x//r),r)
    return square(x,r)

def core_counts():
    # Group parameters by their residue modulo C. For t=4 mod r the
    # second digit fixes one residue of the progression index modulo r.
    residues = {r:{v for v in range(1,r) if (v*(v-4))%r==0 or square(v*(v-4),r)}
                for r in core}
    print("Allowed t residues before lifting:",[sorted(residues[r]) for r in core])
    total,first=0,10**9+1
    for a in range(1,C+1):
        if not all(a%r in residues[r] for r in core):
            continue
        idx,stride=0,1
        for r in core:
            if a%r==4:
                target=(((4-a)//r-8)*pow(C//r,-1,r))%r
                idx+=stride*((target-idx)*pow(stride,-1,r)%r)
                stride*=r
        t0=a+C*idx
        assert all(good(t0,r,'t') for r in core)
        first=min(first,t0)
        if t0<=10**9:
            total+=1+(10**9-t0)//(C*stride)
    assert (total,first)==(5049305,157)
    print("t survivors, first:",total,first)

    # Squarefree sieve by PRIME squares. Check the nonunit residues
    # separately on every surviving progression modulo C.
    limit=10**8
    repeated=bytearray(limit+1)
    for r in range(2,isqrt(limit)+1):
        if all(r%d for d in range(2,isqrt(r)+1)):
            m=r*r
            repeated[m::m]=bytes([1])*(limit//m)
    total=0
    for a in range(1,C+1):
        if any(a%r and not square(a,r) for r in core):
            continue
        ramified=[r for r in core if a%r==0]
        for d in range(a,limit+1,C):
            if d>1 and not repeated[d] and all(good(d,r,'d') for r in ramified):
                total+=1
    assert total==1899475
    print("d survivors:",total)

def graph():
    # Euler's sieve followed by direct factorization of q-1.
    lp=array('I',[0])*H
    primes=[]
    for n in range(2,H):
        if not lp[n]:
            primes.append(n)
            lp[n]=n
        for p in primes:
            if p>lp[n] or p*n>=H:
                break
            lp[p*n]=p
    ps=[p for p in primes if p>19 and all(p%r!=1 for r in core)]
    assert len(ps)==61560 and ps[:6]==[23,37,47,59,67,73]
    idx={p:i for i,p in enumerate(ps)}
    before=[[] for p in ps]
    after=[[] for p in ps]
    for i,q in enumerate(ps):
        n=q-1
        while n>1:
            p=lp[n]
            if p in idx:
                before[i].append(idx[p])
                after[idx[p]].append(i)
            while n%p==0:
                n//=p
    return ps,before,after

def weights(ps,c):
    return [max(0,recip(r)-c*(r.bit_length()-1)) for r in ps]

def price(i,j,remaining):
    cost=min(remaining[i],remaining[j])
    remaining[i]-=cost
    remaining[j]-=cost
    return cost

def marginal_checks(ps,before,after):
    c=31250
    assert recip(H)<=c*(H.bit_length()-1)
    wt=weights(ps,c)
    fixed=sum(map(recip,core))+c*K+B//20
    assert fixed==605787328142
    suffix=[0]*(len(ps)+1)
    left=wt[:]
    for i in reversed(range(len(ps))):
        saved=sum(price(i,j,left) for j in after[i])
        suffix[i]=suffix[i+1]+wt[i]-saved
    assert min(left)>=0
    for mode,x,target in [('t',334633587,999999999993),('d',92011794,999999999793)]:
        assert all(good(x,r,mode) for r in core)
        if mode=='d':
            assert all(x%(v*v)!=0 for v in range(2,isqrt(x)+1))
        avail=[0]*len(ps)
        score=fixed
        for i,p in enumerate(ps):
            if i%64==0 and score+suffix[i]<B:
                break
            if good(x,p,mode):
                avail[i]=wt[i]
                score+=wt[i]-sum(price(i,j,avail) for j in before[i])
        assert min(avail)>=0 and score+suffix[i]==target
        print("Marginal stop, parameter, prefix length, upper bound:",mode,x,i,target)

def interval(ps,after):
    c=19048
    assert c*21>=recip(2500000)
    j=next(i for i,p in enumerate(ps) if p>=50000)
    left=weights(ps[:j],c)
    total=sum(left)
    saved=sum(price(v,w,left) for v in range(j) for w in after[v] if w<j)
    assert min(left)>=0 and sum(left)+2*saved==total
    a=sum(map(recip,core))+total-saved
    each=recip(50000)-15*c
    assert (a+c*K,each)==(968773057019,19714280)
    assert 10**235699 < 2**K and 10**236508 < 2**K < 10**236509
    for k,target in [(K,1584),((10**235699).bit_length(),1587),(220000,2131)]:
        v=a+c*k
        assert v+(target-1)*each<=B<v+target*each
        print("Bit ceiling, base, per prime, minimum:",k,v,each,target)

def lower_size(ps,before,after):
    # A separate, unconditional lower bound on size for the fixed core.
    # Price edges in greedy-set order. Any unused capacities are harmless.
    c=173000
    assert recip(H)<=c*(H.bit_length()-1)
    remaining=weights(ps,c)
    original=sum(remaining)
    greedy=set()
    for i in range(len(ps)):
        if not greedy.intersection(before[i]):
            greedy.add(i)
    paid=0
    for i in sorted(greedy,key=lambda i:(ps[i]==23,i)):
        for j in after[i]:
            assert ps[j]%ps[i]==1 and ps[i]<ps[j]
            paid+=price(i,j,remaining)
    assert min(remaining)>=0 and sum(remaining)+2*paid==original
    fixed=sum(recip(p)-c*(p.bit_length()-1) for p in core)
    upper=fixed+original-paid
    assert upper==977271837354 and upper+c*131376<B
    assert 2**131376>2*10**(41*964)
    assert 2*10**(41*1587)<2**220000
    assert 7*965>4*1590 and 1590-2>=1587
    print("Separate size estimate: residual, c, lower bound on log2 n:",upper,c,131376)

def estimates():
    assert sum(Fraction(1,r) for r in core)==Fraction(78073,C)
    assert Fraction(78073,C)+Fraction(1,23)+Fraction(4,37)+Fraction(19,73)<1
    assert C*23**25>10**36
    U=4*2500000**3
    assert (5*U)**2<10**41
    for k in (964,1584,1587):
        assert 20*k<50000 and 41*k<=65319 and k*U<10**(41*k)
        print("Subset size and sufficient lower exponent in n > 2*10^e:",k,41*k)

if __name__=='__main__':
    core_counts()
    ps,before,after=graph()
    marginal_checks(ps,before,after)
    interval(ps,after)
    lower_size(ps,before,after)
    estimates()
    print("Independent finite checks passed. Run GiugaSplit.cs for exhaustive graph scans.")
