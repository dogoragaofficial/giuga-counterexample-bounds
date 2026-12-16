import FromPowerSum
import PrimeBridge
import Other
import GraphPoly
import TableTests
import Funding

/-!
The second extension. This proof includes calls to the Lean native evaluator
in its finite certificate modules. See the separate axiom report for this result.
-/
namespace Giuga

theorem product_above_740000 {n : ℕ} {ps : List ℕ}
    (h : Local.Factors n ps) (hc : Interval.Core ps) :
    10 ^ 41 < (Interval.tail ps).prod :=
  PrimeBridge.core_product h hc
    ⟨Heights.tests0, Heights.coprime0, Heights.tests1, Heights.coprime1⟩
    (ws := Graph.Small.w) (wh := Graph.High.w)
    ⟨Graph.Small.checked Graph.Small.pool_eq, Funding.all_small, GraphPoly.small₀, GraphPoly.small₁⟩
    ⟨Graph.High.checked Graph.High.pool_eq, Funding.all_high, GraphPoly.high₀, GraphPoly.high₁⟩

theorem giuga_740189_prime {n : ℕ} (hn : IsGiugaCounterexample n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p := by
  have h := factors_of_power_sum hn
  obtain ⟨p,hp,hb⟩ := Other.largest h (product_above_740000 h)
  have hp' := Finset.mem_toList.mp hp
  exact ⟨p,Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', hb⟩

theorem power_sum_740189 {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p :=
  giuga_740189_prime ⟨hn, hc, hs⟩

end Giuga
#print axioms Giuga.power_sum_740189
