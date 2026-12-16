import AppendixCStars

/-!
The interval count in Appendix C, with only integer arithmetic. The
star certificate accounts for the small-prime contribution. The bit
length bound and the remaining inequalities are checked here.
-/
namespace Giuga.AppendixC

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 1000000

/-- Count distinct factors in the half-open interval [50000,2500000)
when the supplied factor list has no repetitions. -/
def band (ps : List Nat) := ps.filter (fun p => 50000 ≤ p ∧ p < 2500000)

private theorem fee_covers {p n : Nat} (hp : 0 < p) :
    1000000000000 * (n/p) ≤ fee p * n := by
  have he := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (fee p))
  rw [Nat.succ_mul] at he
  have h : 1000000000000 ≤ fee p * p := by omega
  calc
    _ ≤ fee p * p * (n / p) := Nat.mul_le_mul_right _ h
    _ = fee p * (p * (n / p)) := Nat.mul_assoc _ _ _
    _ ≤ fee p * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n p)

private theorem all_fees {ps : List Nat} {n : Nat} (h : ∀ p ∈ ps, 0 < p) :
    1000000000000 * (ps.map (fun p => n/p)).sum ≤ (ps.map fee).sum * n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add (fee_covers hp) (ih ht)

private theorem bits_product {ps : List Nat} (h : ∀ p ∈ ps, 0 < p) :
    2 ^ (ps.map Nat.log2).sum ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.sum_cons, Nat.pow_add, List.prod_cons]
    exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt hp)) (ih ht)

private theorem medium {p : Nat} (hp : 50000 ≤ p) :
    fee p ≤ 19048 * p.log2 + 19714280 := by
  have hl : 15 ≤ p.log2 := (Nat.le_log2 (by omega : p ≠ 0)).mpr (by omega)
  have hc : fee p < 20000001 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
    omega
  omega

private theorem large {p : Nat} (hp : 2500000 ≤ p) :
    fee p ≤ 19048 * p.log2 := by
  have hl : 21 ≤ p.log2 := (Nat.le_log2 (by omega : p ≠ 0)).mpr (by omega)
  have hc : fee p < 400001 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
    omega
  omega

private theorem allowance (ps : List Nat) :
    (ps.map fee).sum ≤ paid (ps.filter (fun p => p ≤ 49999)) +
      19048 * (ps.map Nat.log2).sum + 19714280 * (band ps).length := by
  unfold band
  induction ps with
  | nil => simp [paid]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.filter_cons, List.filter_cons]
    by_cases h : p ≤ 49999
    · have h' : ¬ (50000 ≤ p ∧ p < 2500000) := by omega
      simp only [decide_eq_true h, decide_eq_false h', ↓reduceIte, Bool.false_eq_true, paid]
      have hfee : fee p ≤ price p + 19048 * p.log2 := by
        unfold price
        split <;> omega
      omega
    · by_cases k : p < 2500000
      · have hk : 50000 ≤ p ∧ p < 2500000 := by omega
        simp only [decide_eq_false h, decide_eq_true hk, ↓reduceIte,
          Bool.false_eq_true, List.length_cons]
        have := medium hk.1
        omega
      · have hk : ¬ (50000 ≤ p ∧ p < 2500000) := by omega
        simp only [decide_eq_false h, decide_eq_false hk, ↓reduceIte, Bool.false_eq_true]
        have := large (Nat.le_of_not_gt k)
        omega

/-- The arithmetic statement for a list of prime divisors. No external
numerical comparison is assumed. -/
theorem intervalCount {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (hr : ∀ p ∈ [5,7,13,17,19], p ∈ ps) (hu : n < 10^235699) :
    1587 ≤ (band ps).length := by
  have hp : ∀ p ∈ ps, 0 < p := fun p hm => (h.divisors p hm).1
  have ho : 1000000000000 < (ps.map fee).sum := by
    have hh := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left h.reciprocal (by decide : 0 < 1000000000000))
      (all_fees hp)
    rw [Nat.mul_comm 1000000000000 n] at hh
    rw [Nat.mul_comm (ps.map fee).sum n] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  have hl : (ps.map Nat.log2).sum < 782976 := by
    have hb := bits_product hp
    rw [h.product] at hb
    have hw : 10^235699 < 2^782976 := by decide +kernel
    apply Nat.lt_of_not_ge
    intro he
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he) hb)
      (Nat.lt_trans hu hw)
  have hs := smallBudget h hr
  have ha := allowance ps
  omega

end Giuga.AppendixC

#print axioms Giuga.AppendixC.intervalCount
