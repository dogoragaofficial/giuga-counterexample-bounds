"""Check the critical count prices in Hughes, edition 7. Supply MaxLeanCertL5.lean."""
import re,sys
from math import isqrt,prod
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
C,Q=325078,10**8
b=bytearray([1])*(C+1)
for p in range(2,isqrt(C)+1):
    if b[p]: b[p*p::p]=bytes((C-p*p)//p+1)
fixed=(5,7,13)
P=[p for p in range(17,C) if b[p] and all((p-1)%q for q in fixed)]
U={p:(C*Q+p-1)//p-Q for p in P}
total=sum(U.values())
cost=0
s=Path(sys.argv[1]).read_text(encoding='utf-8')
for key,count in (('packedLeafL5',9182),('packedCoreL5',1752)):
    value=re.search(key+r'\s*:\s*Nat\s*:=\s*(0x[0-9A-Fa-f]+)',s).group(1)
    data=int(value,16).to_bytes(count*16,'little')
    for j in range(count):
        x=int.from_bytes(data[16*j:16*(j+1)],'little')
        p=2*(x&0x3ffff)+1
        q=2*((x>>18)&0x3ffff)+1
        a=(x>>36)&((1<<46)-1)
        assert p<q and (q-1)%p==0 and p in U and q in U
        U[p]-=a
        U[q]-=a
        cost+=a
assert min(U.values())>=0
G=[]
bad=set()
for p in P:
    if p>321053:break
    if p not in bad:
        G.append(p)
        bad.update(range(2*p+1,C,2*p))
assert len(G)==8132
res=sorted(U[p] for p in G)
assert 58021978*455<=264*Q # 1 - 1/5 - 1/7 - 1/13 = 264/455
lower=3*Q+C*58021978-(total-cost)
budget=8138*Q-lower
remainder=budget-3*(Q-C)
assert lower==813412331841 and 4*(Q-C)>budget
assert sum(res[:3104])<remainder<=sum(res[:3105])
print('All scaled by 10^8. Count lower numerator, available loss, loss left at t=3:')
print(lower,budget,remainder)
print('Loss for cheapest 3104 and 3105 omissions:',sum(res[:3104]),sum(res[:3105]))
W=(set(G)|set(fixed)|{321073,321109,321143,321169})-{97387}
assert len(W)==8138 and len(W-(set(G[:-129])|set(fixed)))==133
assert all(b[p] and not any(q in W for q in range(2*p+1,321170,2*p)) for p in W)
B=10**22
lo=sum(B//p for p in W)
assert B<lo and (lo+len(W)-B)*max(W)<B
n=prod(W)
assert sum(p%4==3 for p in W)==4032 and (sum(W)-n-1)%8==0
assert (n//5)%5==2
print('W321169: 8138 primes, 133 outside the S6 reference set, cofactor at 5 is 2.')

