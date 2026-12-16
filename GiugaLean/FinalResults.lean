import StrengthenedBounds
import FinalAppendixA
import AppendixCSieveFinal
import SecondBounds

/-! All conclusions in the manuscript, with the three cases separated.
The two components in the last case have different dependency lists.
Use AppendixC.power_sum_1587 for the interval statement alone. -/
namespace Giuga.Final
set_option exponentiation.threshold 1000000

theorem missing_core {n : ℕ} (h : IsGiugaCounterexample n)
    (missing : ¬ (5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n)) :
    434 ≤ (n.primeFactors.toList.filter (fun p => decide (740000 < p))).length ∧
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 746231 ≤ p :=
  ⟨Second.many_large_factors h missing, Second.noncore_prime h missing⟩

theorem conditional {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10 ^ 235699) :
    1587 ≤ (n.primeFactors.toList.filter (fun p => 50000 ≤ p ∧ p < 2500000)).length ∧
    10 ^ 9 * (n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1)) ^ 3 < n :=
  ⟨AppendixC.power_sum_1587 h hd hu, AppendixC.power_sum_cube h hd hu _
    (Finset.max'_mem _ _)⟩

/-- All conclusions as implications from the power-sum hypothesis.
The last size test is strict. The threshold 10^66501 is inclusive. -/
theorem all_bounds {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    let K := n.primeFactors.card
    let P := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn)
    8146 ≤ K ∧ 740189 ≤ P ∧
    (¬ (5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n) →
      434 ≤ (n.primeFactors.toList.filter (fun p => decide (740000 < p))).length ∧
      746231 ≤ P) ∧
    (K = 8146 → 10 ^ 86566 < n ∧ 10 ^ 4762 < P) ∧
    (K ≤ 8273 → 10 ^ 66501 < n ∧ 10 ^ 332 < P) ∧
    (n ≤ 10 ^ 66501 → 8274 ≤ K) ∧
    (146965 ∣ n → n < 10 ^ 235699 →
      1587 ≤ (n.primeFactors.toList.filter (fun p => 50000 ≤ p ∧ p < 2500000)).length ∧
      10 ^ 9 * P ^ 3 < n) := by
  have h : IsGiugaCounterexample n := ⟨hn,hc,hs⟩
  have hn0 : n ≠ 0 := by omega
  have largest {b : ℕ} (hex : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ b ≤ p) :
      b ≤ n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn) := by
    obtain ⟨p,hp,hd,hb⟩ := hex
    exact hb.trans (Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩))
  exact ⟨Second.count h, largest (Strengthened.prime h),
    fun hm => ⟨(missing_core h hm).1, largest (missing_core h hm).2⟩,
    exact_count h, low_count h, count_of_size h, conditional h⟩

end Giuga.Final
#print axioms Giuga.Final.missing_core
#print axioms Giuga.Final.conditional
#print axioms Giuga.Final.all_bounds
