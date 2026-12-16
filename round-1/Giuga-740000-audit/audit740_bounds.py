"""Second check, independent of the submitted verifier's executable code.

Run audit740_crt.py first. The CRT bit lengths are read from expected.txt,
validated in full by that script. This script checks all remaining data and
the four final bounds. Both scripts take the certificate directory as argv[1].
"""
import json, sys
from collections import defaultdict, deque
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
from gmpy2 import mpz
from audit740_crt import load_data

if not __debug__:
    raise SystemExit("Enable assertions")

Q, L, R, W, A = 740000, 65536, 1023, 10000, 10**10
fixed = {5,7,13}

def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x)+1))

def divisors(x):
    out = set()
    while x%2 == 0:
        x //= 2
    r = 3
    while r*r <= x:
        while x % r == 0:
            out.add(r)
            x //= r
        r += 2
    if x > 1:
        out.add(x)
    return out

# Independent rigorous logarithms. For u=a/b in [0,1/3], the scaled
# sum of u^(2i+1)/(2i+1), truncated and floored term by term, misses
# by <22. The 21 discarded fractional parts cost <21 and the scaled
# tail costs < 2^64 / 9^21 < 1. The factor 2 cancels in the ratio.
def series(a,b):
    assert 0 <= 3*a <= b and 2**64 < 9**21
    x,y = a<<64,b
    s = 0
    for k in range(1,42,2):
        s += x//(k*y)
        x *= a*a
        y *= b*b
    return s

def lg(p,den=series(1,3)):
    k = p.bit_length()-1
    u = series(p-2**k,p+2**k)
    q = (L*u)//(den+22)
    assert (u+22)*L < (q+1)*den
    return k*L + q

# Utility operations in F_p[X], coefficients in increasing order.
def trim(a):
    while a and a[-1]==0:
        a.pop()
    return a

def remainder(a,b,p):
    a = trim(a[:])
    inv = pow(b[-1], -1, p)
    while len(a)>=len(b):
        factor, offset = a[-1]*inv%p, len(a)-len(b)
        for i,v in enumerate(b):
            a[offset+i]=(a[offset+i]-factor*v)%p
        trim(a)
    return a

def no_root(coeff,p):
    # gcd(F, X^p-X) = 1 precludes a root modulo the prime p.
    assert prime(p)
    f = trim([int(v%p) for v in coeff])
    assert len(f)>1
    def multiply(a,b):
        v=[0]*(len(a)+len(b))
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                v[i+j]=(v[i+j]+x*y)%p
        return remainder(v,f,p)
    n,x,z = p,[0,1],[1]
    while n:
        if n%2:
            z=multiply(z,x)
        n//=2
        x=multiply(x,x)
    z += [0,0]
    z[1]=(z[1]-1)%p
    trim(z)
    while z:
        f,z=z,remainder(f,z,p)
    assert len(f)==1

def simultaneous_residues(coeff,mods):
    if len(mods)==1:
        yield [int(x % mods[0]) for x in coeff]
        return
    k=len(mods)//2
    for side in (mods[:k],mods[k:]):
        d=prod(side)
        yield from simultaneous_residues([x%d for x in coeff],side)

def polynomial(archive,name,rule,mod):
    coeff=[mpz(x.decode(),16) for x in archive.read(name).split()]
    assert len(coeff)==11 and coeff[-1]
    no_root(coeff,mod)
    X=mpz(10)**65319
    mass=0
    for x in reversed(coeff):
        mass=mass*X+abs(x)
    assert X.bit_length()==216986
    bybase={}
    scores=defaultdict(int)
    for line in archive.read(rule).splitlines():
        p,b,q,e,t=map(int,line.split())
        assert p not in bybase and 0<=b<=10 and 0<=t<=10
        points=bybase[p]=[]
        if b and p in logs:
            points.append((p,p*p,b))
            scores[p]+=2*b*logs[p]
        if t and q in logs:
            assert p in logs and e>=1 and q%p**e==1
            points.append((1,p**e,t))
            scores[q]+=e*t*logs[p]
    rows=[ls for ls in bybase.values() if ls]
    mods=[mpz(max(step**k for _,step,k in ls)) for ls in rows]
    count=0
    for ls,values in zip(rows,simultaneous_residues(coeff,mods),strict=True):
        for start,step,k in ls:
            # Directly form F(start + step*Z) by polynomial Horner.
            m=step**k
            a=[0]
            for c in reversed(values):
                v=[0]*(len(a)+1)
                for i,x in enumerate(a):
                    v[i]+=start*x
                    v[i+1]+=step*x
                v[0]+=c
                a=[x%m for x in v]
            assert not any(a)
            count+=1
    print("Polynomial, no-root prime, substitutions, H:",name,mod,count,mass.bit_length())
    return scores,mass.bit_length()

def check_layers(spec):
    masks={int(p):v for p,v in spec['black'].items()}
    layers={int(m):v for m,v in spec['white'].items()}
    assert len(masks)==len(spec['black']) and len(layers)==len(spec['white'])
    scores=defaultdict(int)
    def bits(v):
        assert type(v) is int and 0<v<=R
        return [i for i in range(10) if v & (1<<i)]
    for p,v in masks.items():
        assert p in logs
        scores[p]=2*W*logs[p]*sum(2**i for i in bits(v))
    per=defaultdict(set)
    shared=0
    for m,(r,v,items) in layers.items():
        assert type(r) is int and r in logs and 1<m<=Q
        d,k=m,0
        while d%r==0:
            d//=r
            k+=1
        assert d==1 and k>=1
        for i in bits(v):
            assert not masks.get(r,0)&(1<<i)
            per[i,r].add(k)
        paid=0
        for q,u in items:
            assert type(q) is int and q in logs and (q-1)%m==0
            assert type(u) is int and u>=0
            scores[q]+=u*logs[r]
            paid+=u
        assert paid<=sum(W*(1<<i) for i in bits(v))
        shared+=int(len(items)>1)
    for levels in per.values():
        assert levels==set(range(1,max(levels)+1))
    print("Predecessor layers, shared layers:",len(layers),shared)
    return scores

def other_prefixes():
    unit=10**12
    weights={p:-(-unit//p) for p in P}
    small=[p for p in P if 2<p<=13]
    edges=sorted(((p,q) for q in P for p in prev[q] if p>13),reverse=True)
    bounds=[]
    for mask in range(32):
        S={p for i,p in enumerate(small) if mask & 2**i}
        if S==fixed or any(prev[p]&S for p in S):
            continue
        avail={p:weights[p] for p in P if p>13 and not prev[p]&S}
        saved=0
        for p,q in edges:
            if p in avail and q in avail:
                w=min(avail[p],avail[q])
                avail[p]-=w
                avail[q]-=w
                saved+=w
        bounds.append((saved+sum(avail.values())+sum(weights[p] for p in S),sorted(S)))
    assert len(bounds)==14 and max(bounds)==(997401481131,[5,7])
    assert Fraction(max(bounds)[0],unit)+Fraction(50,735000)<1
    print("Other prefixes:",len(bounds),max(bounds))
    # Optional consequence of B_740000 > 10^41. If P(n) < 740189,
    # the 14 other prefixes can receive at most 14 more reciprocals.
    # The fixed prefix permits just the six primes listed below.
    extra=[q for q in range(Q+1,740189) if prime(q)]
    allowed=[q for q in extra if all(q%p!=1 for p in fixed)]
    assert len(extra)==14 and Fraction(max(bounds)[0],unit)+Fraction(len(extra),Q)<1
    assert allowed==[740023,740053,740059,740087,740099,740123]
    assert prod(allowed)<10**41 and prime(740189)
    print("Optional extension: primes after Q below 740189, eligible:",len(extra),allowed)

def coverage(w):
    # Separate augmenting-path implementation on two copies of the graph.
    nb={p:[] for p in w}
    for q in w:
        for p in prev[q]:
            if p not in w:
                continue
            nb[p].append(q)
            nb[q].append(p)
    remaining=w.copy()
    flow={q:{} for q in w}
    for root in sorted(w,key=lambda p:len(nb[p])):
        spare=w[root]
        while spare>0:
            left={root:None}
            right={}
            todo=deque([root])
            end=None
            while todo and end is None:
                p=todo.popleft()
                for q in nb[p]:
                    if q in right:
                        continue
                    right[q]=p
                    if remaining[q]:
                        end=q
                        break
                    for r in flow[q]:
                        if r not in left:
                            left[r]=q
                            todo.append(r)
            if end is None:
                break
            sent=min(spare,remaining[end])
            q=end
            path=[]
            while q is not None:
                p=right[q]
                src=left[p]
                if src is not None:
                    sent=min(sent,flow[src][p])
                path.append((p,q,src))
                q=src
            assert sent>0
            spare-=sent
            remaining[end]-=sent
            for p,q,src in path:
                flow[q][p]=flow[q].get(p,0)+sent
                if src is not None:
                    flow[src][p]-=sent
                    if flow[src][p]==0:
                        del flow[src][p]
    residual={p:2*x for p,x in w.items()}
    total=0
    for q,items in flow.items():
        for p,f in items.items():
            assert f>0 and max(p,q)%min(p,q)==1 and p!=q
            residual[p]-=f
            residual[q]-=f
            total+=f
    assert min(residual.values())>=0
    return sum(residual.values())+total

def cases(folder,archive,polys):
    rows=[line.split() for line in (folder/'expected.txt').read_text().splitlines()]
    sizes=[int(s[4]) for s in rows if s[0]=='CRT']
    targets=[tuple(map(int,s[-3:])) for s in rows if s[0]=='cutoff,']
    assert len(sizes)==30 and len(targets)==4
    (f,H),(f2,H2)=polys
    for j,(name,limits) in enumerate([('small',[735000,740000]),('full',[735000]),('high',[740000])]):
        spec=json.loads(archive.read(name+'.json'))
        a,b,mu=spec['poly'],spec.get('poly2',0),spec['mu']
        assert all(type(v) is int and v>=0 for v in (a,b,mu))
        z=int(name!='small')
        crt=check_layers(spec)
        rhs=sum((sizes[10*j+i]+32)*2**i for i in range(10))
        c=mu+10*z*(a+b)
        constant=Fraction(mu*rhs,R)+a*H+b*H2-10*z*216985*(a+b)
        unit=A*L*R*W
        base=constant*(unit//A)
        assert base.denominator==1
        weights={}
        for p in P:
            if p not in fixed and (p<=13 or prev[p]&fixed):
                continue
            credit=(a*f[p]+b*f2[p])*R*W+2*mu*crt[p]
            weight=-((-10**6*unit)//p)+c*(logs[p]+1)*R*W-credit
            if p in fixed:
                base+=weight
            elif weight>0:
                weights[p]=weight
        for y in limits:
            dual=coverage({p:v for p,v in weights.items() if p<=y})
            bound=(base+Fraction(dual,2))/(10**6*unit)
            yy,num,den=targets.pop(0)
            assert y==yy and bound==Fraction(num,den)
            e,t,h=(295,50,980) if y==735000 else (41,6,137)
            assert y**(t+1)>10**e and 2**h>10**e
            tail=Fraction(t,y)+Fraction(h*c,10**6*A)
            assert bound+tail<1
            rounded=Fraction(-(-bound*10**9//1),10**9)
            assert rounded+tail<Fraction(999999737,10**9)
            # Optional sharpening, without any change to the graph.
            hh=982 if y==735000 else 137
            cap=2**982 if y==735000 else y**7
            assert 10**e<cap<=y**(t+1) and cap<=2**hh
            better=rounded+Fraction(t,y)+Fraction(hh*c,10**6*A)
            assert better<1
            print(name,y,"ceiling after original tail / 10^12:",-(-(bound+tail)*10**12//1),
                  "stronger tail using rounded main part / 10^12:",-(-better*10**12//1))
    assert not targets

def main(folder):
    global P,prev,logs
    P=[2]+[q for q in range(3,Q+1,2) if prime(q)]
    assert len(P)==59531 and P[-1]==739969
    prev={p:divisors(p-1) for p in P}
    logs={p:lg(p) for p in P}
    other_prefixes()
    with load_data(folder) as data:
        polys=[polynomial(data,'polynomial_00.hex','rules_00.txt',2000081),
               polynomial(data,'size_rebalanced_01.hex','rules_01.txt',2000029)]
        assert [x[1] for x in polys]==[2312805,2331733]
        cases(folder,data,polys)
    print("All independent bounds matched. Use with audit740_crt.py.")

if __name__=='__main__':
    main(Path(sys.argv[1]))
