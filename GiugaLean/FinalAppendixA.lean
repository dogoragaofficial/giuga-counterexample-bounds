import AppendixABridge
import AppendixAEnlarged

/-! The two instances of Appendix A and the equivalent small-size implication.
The only assumptions are the power-sum counterexample and the specified
factor count or size. The enlarged budgets are proved in AppendixAEnlarged. -/
namespace Giuga.Final
set_option exponentiation.threshold 150000

theorem exact_count {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card = 8146) :
    10 ^ 86566 < n ∧ 10 ^ 4762 < n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1) :=
  AppendixA.bridge8146 h hk (AppendixA.enlarged8146 h hk)

theorem low_count {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card ≤ 8273) :
    10 ^ 66501 < n ∧ 10 ^ 332 < n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1) :=
  AppendixA.bridge8273 h hk (AppendixA.enlarged8266 h hk)

theorem count_of_size {n : ℕ} (h : IsGiugaCounterexample n) (hu : n ≤ 10 ^ 66501) :
    8274 ≤ n.primeFactors.card := by
  by_contra hlo
  exact Nat.not_lt_of_ge hu (low_count h (by omega)).1

end Giuga.Final

#print axioms Giuga.Final.exact_count
#print axioms Giuga.Final.low_count
#print axioms Giuga.Final.count_of_size
