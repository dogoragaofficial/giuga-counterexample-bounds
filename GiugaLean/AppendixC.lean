import AppendixCCount
import SecondPrimeLocal

/-!
Appendix C in the paper. The assumption on n is the original power-sum
predicate, divisibility by 146965, and the indicated strict size bound.
The prime factor list contains no repeated entries.
-/
namespace Giuga.AppendixC

set_option exponentiation.threshold 1000000

/-- At least 1587 distinct prime factors are in [50000,2500000). -/
theorem power_sum_1587 {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10^235699) :
    1587 ≤ (n.primeFactors.toList.filter (fun p => 50000 ≤ p ∧ p < 2500000)).length := by
  have hn := h.1
  apply intervalCount (Second.primeInputs h).1 _ hu
  intro p hp
  have check : ∀ i ∈ [5,7,13,17,19], Nat.Prime i ∧ i ∣ 146965 := by decide
  have hc := check p hp
  exact Finset.mem_toList.mpr (Nat.mem_primeFactors.mpr
    ⟨hc.1, Nat.dvd_trans hc.2 hd, by omega⟩)

end Giuga.AppendixC

#print axioms Giuga.AppendixC.power_sum_1587
