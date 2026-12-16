import AppendixCSieveCoverage
import AppendixCQuotient

/-!
The static-star form of Appendix C.1. We charge every prime, including
the five mandatory primes, its residual weight after a 31,250 per-bit
allowance. Thus there is no separate exceptional fee at p > 10^9.
The arithmetic lemmas follow the integer argument in AppendixCCount.

This module takes a general checked mask and a per-quotient savings
bound. The concrete packing and the enumeration are separate inputs.
-/
namespace Giuga.AppendixC.Sieve
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 1500000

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

private theorem large {p : Nat} (hp : 1600000 ≤ p) :
    fee p ≤ 31250 * p.log2 := by
  have hl : 20 ≤ p.log2 := (Nat.le_log2 (by omega : p ≠ 0)).mpr (by omega)
  have hc : fee p < 625001 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
    omega
  omega

private theorem allowance (ps : List Nat) :
    (ps.map fee).sum ≤ paid (ps.filter (fun p => p < 1600000)) +
      31250 * (ps.map Nat.log2).sum := by
  induction ps with
  | nil => simp [paid]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : p < 1600000
    · simp only [decide_eq_true h, ↓reduceIte, paid]
      have hfee : fee p ≤ weight p + 31250 * p.log2 := by unfold weight; omega
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      have := large (Nat.le_of_not_gt h)
      omega

/-- The selected noncore vertices must retain more than 444,297,171,858
units of weight. This follows from the strict reciprocal inequality. -/
theorem necessary {n m b : Nat} {ps : List Nat} {ds : Discounts}
    {good : Nat → Bool} (h : Local.Factors n ps) (hr : ∀ p ∈ core, p ∈ ps)
    (hu : n < 10^235699) (cover : covers m = true) (cert : Good m b ds)
    (hg : ∀ r ∈ ps, r < 1600000 → good r = true) :
    444297171858 + saved good ds < b := by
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
  have hs := covered_bound cover cert h hr hg
  have ha := allowance ps
  omega

/-- A single quotient is impossible when the certified center savings
close the gap. A Boolean relaxation is allowed to accept extra residues. -/
theorem exclude_one {n m b p j : Nat} {ds : Discounts}
    (h : IsGiugaCounterexample n) (hd : 146965 ∣ n) (hu : n < 10^235699)
    (cover : covers m = true) (cert : Good m b ds) (hp : 10^9 < p)
    (tests : ∀ r ∈ n.primeFactors, r ≠ p → Pass j r)
    (row : (∀ r ∈ core, Pass j r) → ∃ good : Nat → Bool,
      (∀ r, Pass j r → good r = true) ∧ b ≤ 444297171858 + saved good ds) :
    False := by
  have hn := h.1
  have hr : ∀ r ∈ core, r ∈ n.primeFactors := by
    have check : ∀ r ∈ core, Nat.Prime r ∧ r ∣ 146965 := by decide
    intro r hmem
    obtain ⟨hprime, hdiv⟩ := check r hmem
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_trans hdiv hd, by omega⟩
  have hsmall : ∀ r ∈ core, r < 10^9 := by decide
  obtain ⟨good, sound, score⟩ := row (fun r hm =>
    tests r (hr r hm) (Nat.ne_of_lt (Nat.lt_trans (hsmall r hm) hp)))
  apply Nat.not_lt_of_ge score
  apply necessary (Second.primeInputs h).1 (fun r hm => Finset.mem_toList.mpr (hr r hm))
    hu cover cert
  intro r hm hlt
  exact sound r (tests r (Finset.mem_toList.mp hm) (by omega))

/-- The quantified bridge leaves only a finite arithmetic check,
independent of n. -/
theorem excludes_of_bound {n m b : Nat} {ds : Discounts}
    (h : IsGiugaCounterexample n) (hd : 146965 ∣ n) (hu : n < 10^235699)
    (cover : covers m = true) (cert : Good m b ds)
    (scan : ∀ j : Nat, 0 < j → j ≤ 10^9 → (∀ r ∈ core, Pass j r) →
      ∃ good : Nat → Bool, (∀ r, Pass j r → good r = true) ∧
        b ≤ 444297171858 + saved good ds) :
    ExcludesSmall n := by
  intro p _ hp j hj huj tests
  exact exclude_one h hd hu cover cert hp tests (scan j hj huj)

/-- The scan uses a slightly stronger threshold, so the resulting
certificate also works with a full-fee allowance for the core. -/
theorem excludesSmall {n m : Nat} {ds : Discounts}
    (h : IsGiugaCounterexample n) (hd : 146965 ∣ n) (hu : n < 10^235699)
    (cover : covers m = true) (cert : Good m 486292112175 ds)
    (scan : ∀ j : Nat, 0 < j → j ≤ 10^9 → (∀ r ∈ core, Pass j r) →
      ∃ good : Nat → Bool, (∀ r, Pass j r → good r = true) ∧
        41995410067 < saved good ds) :
    ExcludesSmall n := by
  apply excludes_of_bound h hd hu cover cert
  intro j hj huj htest
  obtain ⟨good, sound, score⟩ := scan j hj huj htest
  exact ⟨good, sound, by omega⟩

end Giuga.AppendixC.Sieve

#print axioms Giuga.AppendixC.Sieve.excludesSmall
