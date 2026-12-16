"""Verify a limiting example for particular Giuga bounds. Python 3.11+, no packages.
Run python check.py PATH/TO/Giuga.zip using the original Zenodo v1 archive.
Without an argument only the elementary and new mixed-system checks run.
"""
import json, hashlib, sys, zipfile
from pathlib import Path
from math import gcd, isqrt, lcm, prod
if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent

def tree(xs):
    a = list(xs)
    while len(a)>1:
        a = [u*v for u,v in zip(a[::2],a[1::2])] + (a[-1:] if len(a)%2 else [])
    return a[0] if a else 1

ps = list(map(int,(here/'primes.txt').read_text().split()))
S = set(ps)
assert len(ps)==len(S)==13490 and max(S)==740123
assert sorted(S)==ps and ps[0]==5
flags = bytearray([1])*(max(S)+1)
for p in range(2,isqrt(max(S))+1):
    if flags[p]:
        flags[p*p::p] = bytes((max(S)-p*p)//p+1)
assert all(flags[p] for p in ps)
n = tree(ps)
lam = lcm(*(p-1 for p in ps))
assert gcd(n,lam)==1
# Each reciprocal is rounded down by less than 1/B.
B = 10**22
lo = sum(B//p for p in ps)
assert B < lo and (lo+len(ps)-B)*max(S) < B
assert len(ps)%8==2 and sum(p%4==3 for p in ps)%4==0
assert sum(ps)%8==(n+1)%8
assert n%12==1 and (sum(ps)-n-1)%3==0
assert (n-1)%1584==lam%1584==0 and n%146965==0
assert n%34212358580400==21480074757505
for p in (5,7,13,17,19,23,59):
    assert p in S and (n//p-1)%(p*(p-1))==0
assert 37 in S and (n//37)%37==2
assert n>5*10**65319 and n<10**79900
counts=[sum(p>t for p in S) for t in (100000,200000,300000)]
assert all(a>=b for a,b in zip(counts,[5227,2783,465]))
assert sum(p>321053 for p in S)>=7
digits=(n.bit_length()*30103)//100000+1
while n<10**(digits-1): digits-=1
while n>=10**digits: digits+=1
print('Prime count, largest prime, digits, tail counts:',len(S),max(S),digits,counts)
print('Reciprocal numerator floor sum at scale 10^22:',lo)
print('Seven local rules, small progression and seven small-prime checks pass.')
print('Cofactor modulo 37 is 2. This is NOT a Giuga counterexample.')

def published(path):
    with open(path,'rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()=='4cb4cdd9e6f14d46bffee10a63f8b5a8e45228c61bdac943a301aa8d3a1b4e88'
    archive=zipfile.ZipFile(path)
    def data(f): return archive.read('Giuga_MathComp/supplement/digits/'+f)
    def lean(f): return archive.read('Giuga_MathComp/lean/data/'+f)
    def lead(f):
        return max(abs(int(line.split()[-1],16)) for line in data(f).splitlines())
    def assigned(rows):
        powers=[]
        for line in rows.splitlines():
            r,b,q,e,t=map(int,line.split())
            assert not (b and r in S and t and q in S)
            if r in S and b: powers.append(r**(2*b))
            if q in S and t: powers.append(r**(e*t))
        return tree(powers)
    # D_i < |a_d| n^d implies the normalized triangle-height
    # inequality at ANY positive trial X. This checks an inequality
    # only. There is no assumption D_i actually divides the value.
    ds={}
    for file,key in [('prime_cap','tables'),('certificate','certificates'),('size_refinement','certificates')]:
        ts=json.loads(data(file+'.json'))[key]
        margins=[]
        for spec in ts:
            rules=spec['rules']
            if rules not in ds: ds[rules]=assigned(data(rules))
            c=lead(spec['forms'])
            bound=c*n**spec['degree']
            D=ds[rules]
            assert D<bound
            margins.append(bound.bit_length()-D.bit_length()-1)
        print(file,len(ts),'tables. Minimum whole bits of slack:',min(margins))
    assert lean('polyPolyCap00r.txt').split()==data('rules_00.txt').split()
    assert lean('polyPolyCap00f.hex').split()==data('polynomial_00.hex').split()
    for i in range(1,11):
        stem=('polyPolyCap%02d'%i) if i<10 else 'newPolyCap00'
        D=tree(m for p,m in (map(int,row.split()) for row in lean(stem+'m.txt').splitlines()) if p in S)
        if i<=9: assert D==ds['cap_%02d.txt'%i]
        assert D<abs(int(lean(stem+'b.hex'),16))*n
    print('All 11 columns used by Lean PolyCap pass the normalized height tests.')
    # The normalized, absolute homogeneous bound of Lemma 5 is
    # at least its single (10,0,0) term after absolute values.
    for i in (0,1):
        a=json.loads(data('projective_height_%02d.json'%i))
        N=tree(a['primes'])**a['level']
        D=ds['rules_%02d.txt'%i]
        c=abs(int(a['coefficients'][-1],16)) # i=10, j=k=0
        lead0=lead(a['forms'][0])
        # floor(log2) via bit lengths, overestimate LHS and underestimate RHS.
        left=10*D.bit_length()+N.bit_length()
        right=c.bit_length()-1+10*(lead0.bit_length()-1)+100*(n.bit_length()-1)
        assert left<right
        print('Homogeneous table',i,'passes. Slack in bits before tenth root at least',right-left)
    archive.close()

def quotient_stats(a,b):
    # Propose a short block using leading bits. Strictly ordered exact
    # remainders at block end certify all proposed Euclidean steps backwards.
    count=peak=0
    while b:
        drop=max(0,a.bit_length()-512)
        x,y=int(a>>drop),int(b>>drop)
        u,v,w,z=1,0,0,1
        m=k=0
        while y.bit_length()>300 and x>=y:
            q,r=divmod(x,y)
            u,v,w,z=w,z,u-q*w,v-q*z
            x,y=y,r
            m=max(m,q)
            k+=1
        if k:
            l,r=u*a+v*b,w*a+z*b
            if l>r>0:
                a,b=l,r
                count+=k
                peak=max(peak,m)
                continue
        q,r=divmod(a,b)
        count+=1
        peak=max(peak,int(q))
        a,b=b,r
    assert a==1
    return count,peak


def mixed():
    # The high design at bit 512 of the Round 1 certificate.
    spec=json.loads((here/'high-512.json').read_text())
    C=spec['black']
    ell=tree(spec['layers'])
    assert len(set(C))==len(C) and all(2<=p<len(flags) and flags[p] for p in C)
    g=tree(C)
    assert gcd(g,ell)==1
    M=g*g*ell
    E=tree(p for p in C if p in S)**2*gcd(ell,lam)
    assert E**2 > (M*n<<32)
    print('Round 1 high/512 fails. E^2 exceeds 2^32 M n by more than 2^%d.'%
          ((E**2).bit_length()-(M*n<<32).bit_length()-1))
    # Rebuild the CRT representative and check the continued-fraction
    # constant independently of the saved Round 1 output.
    pairs=[(p,1) for p in C]
    while len(pairs)>1:
        pairs=[(a*b,j*b+k*a) for (a,j),(b,k) in zip(pairs[::2],pairs[1::2])] + (pairs[-1:] if len(pairs)%2 else [])
    g0,delta=pairs[0]
    assert g0==g and ell>=2
    r=pow(delta,-1,g)
    u=pow(g,-1,ell)
    c=r+g*((u-r)*u%ell)
    assert c*delta%g==1 and c*g%ell==1 and 0<c<g*ell
    steps,peak=quotient_stats(g*ell,c)
    assert (steps,peak)==(190662,1990593) and 4*(peak+1)<2**32
    print('Mixed-system Euclidean steps and maximum quotient:',steps,peak)

if len(sys.argv)>1: published(sys.argv[1])
else: print('Skipped public tables. Pass Giuga.zip to check them.')
mixed()

