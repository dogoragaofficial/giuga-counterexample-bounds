"""Generate exact division checkpoints for Appendix A from the supplied integer verifier."""
from pathlib import Path
import sys
repo = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
sys.path.insert(0,str(repo/'round-1/Giuga-8146'))
from verify_size import G, N, c, lam
a,b=N,c
k=11
out="""import CheckEuclid
import Reference

/-!
The second Euclidean certificate in Appendix A.
The packed prime list, g and delta are the ones used by the main count proof.
The kernel checks the predecessor lcm, both CRT identities, and each division.
The intermediate pairs are acceleration hints only.
-/
namespace Giuga.AppendixA
open Giuga.Reference
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000
set_option exponentiation.threshold 150000
"""
out+=f'def lam : Nat := {hex(lam)}\ndef N : Nat := g * lam\ndef c : Nat := {hex(c)}\n'
out+="""
theorem crt : 0 < c ∧ c < N ∧ c * delta % g = 1 ∧ c * g % lam = 1 :=
  by decide +kernel

theorem denom_large : 321053 ^ (3*903) < N := by decide +kernel

"""
i=0
while b:
    for _ in range(2**k):
        if not b:break
        a,b=b,a%b
    i+=1
    out+=f'private def a{i} : Nat := {hex(a)}\nprivate def b{i} : Nat := {hex(b)}\n'
out+=f'private theorem block{i} : Euclid.Good 54225 a{i} b{i} := .stop\n'
for j in reversed(range(i)):
    x,y=(f'a{j}',f'b{j}') if j else ('N','c')
    nm=f'private theorem block{j}' if j else 'theorem divisions'
    out+=f'{nm} : Euclid.Good 54225 {x} {y} :=\n  Euclid.block (k := {k}) (by decide +kernel) (by decide +kernel) block{j+1}\n'
out+="""
theorem approximation (z : Nat) (i : Int) (hz : 0 < z) (hu : z < N) :
    N < 10 ^ 6 * z * (i * (N : Int) - (z : Int) * (c : Int)).natAbs :=
  Euclid.distance divisions (Nat.le_of_lt crt.2.1) (by decide) z i hz hu

theorem lam_eq : (primes.map (fun p => p-1)).foldl Nat.lcm 1 = lam := by
  decide +kernel

#print axioms approximation
#print axioms lam_eq
#print axioms crt
end Giuga.AppendixA
"""
Path('AppendixACF.lean').write_text(out,encoding='utf-8',newline='\n')
