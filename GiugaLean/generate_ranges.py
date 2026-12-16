from pathlib import Path
import sys
repo = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
sys.path.insert(0,str(repo/'round-1/Giuga-8146'))
from verify_refinements import G, N, g, losses, slacks, D, L
from itertools import accumulate
from math import prod
out = """import Reference
/-!
Prefixes of the sorted unused capacities in the allocations of Appendix A.
These lists define the precise right inputs to the two hypotheses (24).
Regenerate with generate_ranges.py. Their derivation is outside this module.
-/
namespace Giuga.AppendixA
def decodeCosts : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => z % (2^48) :: decodeCosts n (z / (2^48))

"""
def pack(xs):
    assert all(0<=x<2**48 for x in xs)
    return hex(sum(x<<(48*i) for i,x in enumerate(xs)))
out+=f'def baseCosts : List Nat := decodeCosts 904 {pack(slacks[:904])}\n'
W=list(accumulate(G[::-1][:904],lambda x,y:x*y,initial=1))
A=list(accumulate(slacks,initial=0))
for B,K,max_s,e,j in [(334000,8146,280,86566,4762),(368000,8266,903,66501,332)]:
    value,other = losses(B)
    h = K-len(G)
    reserve = value - (B-K)*L
    O = list(accumulate(other,initial=0))
    i = 0
    vertices=[]
    while i <= max_s:
        t = (min(reserve-O[i], h*L+D-A[i])-1)//996000000000
        def ok(m):
            return g*N*4**i > (10**(e+6))*W[m]**6 and N*4**i > 10**(6+(j-8)*t+8*(m+h))*W[m]**5
        mn, mx=i,max_s+1
        assert ok(mn)
        while mn+1<mx:
            mid=(mn+mx)//2
            if ok(mid): mn=mid
            else:mx=mid
        vertices.append((i,mn,t))
        i=mn+1
    print(B,len(vertices),vertices)
    out+=f'def costs{B} : List Nat := decodeCosts {max_s+1} {pack(other[:max_s+1])}\n'
    out+=f'def cuts{B} : List (Nat × Nat) := {[(m,t) for l,m,t in vertices]}\n'
out+='end Giuga.AppendixA\n'
Path('AppendixAData.lean').write_text(out,encoding='utf-8',newline='\n')
