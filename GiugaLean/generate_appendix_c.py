"""Build the Appendix C star certificate from the original GiugaLean modules.
Run with the original GiugaLean directory as argument. All generated data
are checked in the kernel; Python's sieve and packing need not be trusted.
"""
from pathlib import Path
import sys
import importlib.util
root = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('packer',root/'generate_other.py')
g=importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
g.LIMIT = 49999
D = (5,7,13,17,19)
g.prices = {p: (10**12+p-1)//p - (0 if p < 23 else 19048*(p.bit_length()-1))
            for p in g.odd_primes()}
rows = list(g.stars(D, (3,)))
packed, mask, cost = g.encode(rows)
assert cost == 953807729147
a=(root/'OtherCore.lean').read_text(encoding='utf8')
a=a[:a.index('theorem masks_append')].replace('namespace Giuga.Other','namespace Giuga.AppendixC').replace('def price (p : Nat) := (1000000000000 + p - 1) / p','''def fee (p : Nat) := (1000000000000 + p - 1) / p
def price (p : Nat) := fee p - (if p < 23 then 0 else 19048 * p.log2)''')
b=(root/'OtherProof.lean').read_text(encoding='utf8')
b=b[b.index('variable {n : Nat}'):b.index('private theorem price_covers')] + b[b.index('/-! Each coverage'):b.index('theorem contradiction')]
b=b.replace('740000','49999').replace('370000','25000')
b=b[:b.index(', 227, 229')] + ']' + b[b.index('\n\nprivate theorem divisors_valid'):]
c=f"""
/-- A witness for the 1,620 disjoint stars and their total budget. -/
private def rows : List Star := decodeRows {len(rows)} {packed:#x}
private def mask : Nat := {mask:#x}

private theorem certified : Good mask 953807729147 :=
  ⟨rows, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem covered : covers [5,7,13,17,19] [3] mask = true := by decide +kernel

theorem smallBudget {{n : Nat}} {{ps : List Nat}} (h : Local.Factors n ps)
    (hr : ∀ p ∈ [5,7,13,17,19], p ∈ ps) :
    paid (ps.filter (fun p => p ≤ 49999)) ≤ 953807729147 := by
  apply certificate_bound covered certified h hr
  have h7 := hr 7 (by simp)
  have no3 : 3 ∉ ps := fun hp => h.normal 3 hp 7 h7 (by decide)
  simpa using no3

end Giuga.AppendixC

#print axioms Giuga.AppendixC.smallBudget
"""
header="""/-!
Appendix C. Weighted stars for primes below 50,000. Adapted from
GiugaLean/OtherCore.lean and OtherProof.lean. See generate_appendix_c.py.
All concrete tests use kernel reduction. The mandatory primes pay their
full fee. Each other prime pays the fee after a binary logarithm rebate.
-/
"""
a=a.replace('import Local\n','import Local\n\n'+header)
(here/'AppendixCStars.lean').write_bytes((a+b+c).encode('utf-8'))
print(len(rows),sum(len(leaves)+1 for p,leaves in rows),cost)
