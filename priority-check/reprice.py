from pathlib import Path
import math,sys,zipfile,json,hashlib
from collections import defaultdict
from fractions import Fraction
from math import isqrt
from collections import deque
if not __debug__: raise RuntimeError("Enable assertions")
with open(sys.argv[1],"rb") as f:
 assert hashlib.file_digest(f,"sha256").hexdigest()=="4cb4cdd9e6f14d46bffee10a63f8b5a8e45228c61bdac943a301aa8d3a1b4e88"
# Sieve, rigorous logarithms and doubled integer flow from Round 1.
Q=740188
def sieve():
    flags = bytearray([1])*(Q+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(Q)+1):
        if flags[p]:
            flags[p*p::p] = bytes((Q-p*p)//p + 1)
    return [p for p in range(2, Q+1) if flags[p]]

def log_floor(x):
    # Enclose the normalized mantissa and verify all 16 binary decisions.
    y = x.bit_length()-1
    h = 1 << 80
    lo = hi = (x*h) >> y
    assert (lo << y) == x*h
    for _ in range(16):
        lo, hi = lo*lo//h, (hi*hi+h-1)//h
        y *= 2
        if lo >= 2*h:
            lo, hi = lo//2, (hi+1)//2
            y += 1
        else:
            assert hi < 2*h
    return y

def graph(weights):
    # Prices arise from a flow on a bipartite double cover. Verification
    # below uses only the actual edges, charges and available weights.
    keys=list(weights)
    ix={p:i for i,p in enumerate(keys)}
    n=len(keys)
    src,sink=2*n,2*n+1
    adj=[[] for _ in range(sink+1)]
    end=[]
    cap=[]
    def link(u,v,c):
        j=len(end)
        adj[u].append(j)
        adj[v].append(j+1)
        end.extend((v,u))
        cap.extend((c,0))
        return j
    pairs=[]
    for i,p in enumerate(keys):
        link(src,i,weights[p])
        link(n+i,sink,weights[p])
        for q in range(2*p+1,Q+1,2*p):
            if q in ix:
                j=ix[q]
                f=min(weights[p],weights[q])
                pairs.append((p,q,link(i,n+j,f),link(j,n+i,f)))
    def send(u,f):
        if u==sink: return f
        while pos[u]<len(adj[u]):
            e=adj[u][pos[u]]
            v=end[e]
            if cap[e] and level[v]==level[u]+1:
                t=send(v,min(f,cap[e]))
                if t:
                    cap[e]-=t
                    cap[e^1]+=t
                    return t
            pos[u]+=1
        return 0
    bound=sum(weights.values())
    while True:
        level=[-1]*len(adj)
        level[src]=0
        queue=deque([src])
        while queue:
            u=queue.popleft()
            for e in adj[u]:
                v=end[e]
                if cap[e] and level[v]<0:
                    level[v]=level[u]+1
                    queue.append(v)
        if level[sink]<0: break
        pos=[0]*len(adj)
        while send(src,bound): pass
    paid=defaultdict(int)
    saved=0
    for p,q,i,j in pairs:
        t=cap[i^1]+cap[j^1]
        assert t>=0 and p<q and (q-1)%p==0
        paid[p]+=t
        paid[q]+=t
        saved+=t
    assert all(paid[p]<=2*weights[p] for p in keys)
    return 2*bound-saved


z=zipfile.ZipFile(sys.argv[1])
def read(f):return z.read('Giuga_MathComp/supplement/digits/'+f)
table=json.loads(read('prime_cap.json'))['tables']
P=sieve()
ps=[p for p in P if p in (5,7,13) or p>=17 and all((p-1)%q for q in (5,7,13))]
U=10**6*65536
D=U*10**6
deg=sum(s['numerator']*s['degree'] for s in table)
def lg(p):
 return log_floor(p)
from functools import lru_cache
lg=lru_cache(None)(lg)
pen=defaultdict(int)
for s in table:
 for row in read(s['rules']).splitlines():
  r,b,q,e,t=map(int,row.split())
  v=lg(r)*s['numerator']
  if b:pen[r]+=2*b*v
  if t:pen[q]+=e*t*v
def wt(p):
 return (D+p-1)//p+deg*(p**1024).bit_length()*64-pen[p]
F=sum(wt(p) for p in [5,7,13])
W={p:w for p in ps if p>=17 and (w:=wt(p))>0}
# Positive t uses X=10^t. The -1 row uses Theorem 2 and the
# first homogeneous table on page 10 in the normalized inequality.
for t,caps in [(65253,[721282,740188]),(65319,[721576,721577,740188]),(-1,[721738,721739,740188])]:
 X=10**t if t>0 else 5*10**65319
 xp=[X**i for i in range(11)]
 loglo=Fraction(t*332192,100000) if t>0 else Fraction(65319*332192+232192,100000)
 c=0
 for i,s in enumerate(table):
  a=[[int(x,16) for x in row.split()] for row in read(s['forms']).splitlines()]
  h=max(sum(abs(v)*z for v,z in zip(poly,xp)) for poly in a).bit_length()
  if t<0 and i==0:h=2310934
  c+=s['numerator']*65536*(h+s['degree']*((22 if t==65253 else 0)-loglo))
 for cap in caps:
  v=(c+F+Fraction(graph({p:w for p,w in W.items() if p<=cap}),2))/D
  print(t,cap,v,float(v),flush=True)
  assert (v<1)==(cap<={65253:721282,65319:721576,-1:721738}[t])

