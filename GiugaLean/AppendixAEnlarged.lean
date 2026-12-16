import AppendixAEnlargedChecks
import AppendixAPrefix

/-!
The enlarged allocation inequalities in (24) for the actual prime
factors of a Giuga counterexample. Both count omissions against the
same 8135 original primes as AppendixAPrefix.original_budget.
-/
namespace Giuga.AppendixA

/-- The enlarged budget at 334000 for exactly 8146 prime factors. -/
theorem enlarged8146 {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card = 8146) :
    let ps := n.primeFactors.toList
    let omissions := (Reference.primes.filter (fun p => decide (p ∉ ps))).length
    cost case8146.costs omissions (Count.largeCount ps) < case8146.reserve := by
  have hc := (initial h (by omega)).1
  exact Enlarged.budget Enlarged.cert8146 (Second.primeInputs h).1 hc
    (by simpa only [Finset.length_toList] using Nat.le_of_eq hk)

/-- The enlarged budget at 368000 after the initial reduction to 8266. -/
theorem enlarged8266 {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card ≤ 8273) :
    let ps := n.primeFactors.toList
    let omissions := (Reference.primes.filter (fun p => decide (p ∉ ps))).length
    cost case8266.costs omissions (Count.largeCount ps) < case8266.reserve := by
  obtain ⟨hc, _, hcap, _⟩ := initial h hk
  exact Enlarged.budget Enlarged.cert8266 (Second.primeInputs h).1 hc
    (by simpa only [Finset.length_toList] using hcap)

end Giuga.AppendixA

#print axioms Giuga.AppendixA.enlarged8146
#print axioms Giuga.AppendixA.enlarged8266
