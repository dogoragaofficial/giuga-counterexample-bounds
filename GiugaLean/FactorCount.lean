import FromPowerSum
import Prefix
import Critical
import Decompose
import ReferenceCF

/-!
The factor count extension. All numerical and combinatorial hypotheses are
discharged before the theorem about the original power sum.
-/
namespace Giuga

private theorem close_cases {n v : Nat} {S : List Nat}
    (h : Local.Factors n S) (hc : Interval.Core S)
    (hv : 0 < v) (hid : Count.cofactorSum n S = v * n + 1)
    (hr : (v + 1) % 8 = S.length % 8) (hlt : S.length < 8146) : False := by
  let s := (Reference.primes.filter (fun p => decide (p ∉ S))).length
  have hc' : Count.Input S n v s := Critical.input h hc hv hid hr
  obtain ⟨hk, hval, hcases⟩ := Count.count_cases hc' hlt
  subst v
  have ht : Count.largeCount S ≤ 3 := by omega
  have hs : s < Recurrence.cap (Count.largeCount S) := by
    unfold Recurrence.cap
    split_ifs <;> omega
  have data := Decompose.build (s := s) (t := Count.largeCount S)
    h.nodup (fun p hp => (h.divisors p hp).1) h.product hid hk rfl rfl
  exact Recurrence.exclude data Reference.g_lower Reference.approx ht hs

/-- A composite solution to Giuga's power congruence has at least 8146 distinct
prime factors. There is no upper bound hypothesis on n. -/
theorem giuga_8146_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    8146 ≤ n.primeFactors.card := by
  apply Nat.le_of_not_gt
  intro small
  have h := factors_of_power_sum hn
  have hc := Prefix.forced (giuga_primeFactors_normal hn) (giuga_recip_sum_gt_one hn) small
  obtain ⟨v,hv,hid⟩ := h.identity
  have hr := residue_of_power_sum hn (v := v) hid
  exact close_cases h hc hv hid hr (by simpa only [Finset.length_toList] using small)

/-- The same result with the power sum and all premises displayed. -/
theorem power_sum_8146 {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    8146 ≤ n.primeFactors.card :=
  giuga_8146_primes ⟨hn, hc, hs⟩

end Giuga
#print axioms Giuga.power_sum_8146
