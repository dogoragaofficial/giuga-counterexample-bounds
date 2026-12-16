import FactorCount
import LargestPrime

/-!
Two restrictions on a hypothetical composite solution to Giuga's congruence.
Each constituent theorem is audited separately since only the largest-prime
result uses native decision procedures.
-/
namespace Giuga

theorem counterexample_bounds {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    8146 ≤ n.primeFactors.card ∧
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p :=
  ⟨power_sum_8146 hn hc hs, power_sum_740189 hn hc hs⟩

end Giuga

#print Giuga.counterexample_bounds
#print axioms Giuga.power_sum_8146
#print axioms Giuga.power_sum_740189
