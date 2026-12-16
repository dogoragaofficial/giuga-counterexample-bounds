import AppendixC
import Mathlib.Tactic.Ring

/-!
Appendix C.1. Quotient restrictions and the final implication. The large
enumeration that rules out small quotients is an explicit hypothesis
of the intermediate implication. AppendixCSieveFinal.lean proves it.
-/
namespace Giuga.AppendixC

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 800000

/-- The nonzero, quadratic-residue and exceptional-lift tests. The last
one is written with addition to avoid truncated subtraction on ℕ. -/
def Pass (j r : ℕ) : Prop :=
  ¬ r ∣ j ∧
  (∃ x : ZMod r, (j : ZMod r) * ((j : ZMod r) - 4) = x ^ 2) ∧
  ((j : ZMod r) = 4 → (j : ZMod (r^2)) + 8 * (r : ZMod (r^2)) = 4)

private theorem test {n p r j : ℕ} (f : Local.Factors n n.primeFactors.toList)
    (hp : p ∈ n.primeFactors.toList) (hr : r ∈ n.primeFactors.toList)
    (hne : r ≠ p) (e : n/p = 1 + j*p*(p-1)) : Pass j r := by
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)
  have pr := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hr)
  have hpos := pp.two_le
  have hc := f.cross hr hp hne
  have hz : ((n/p : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc
  have eq (m : ℕ) : ((n/p : ℕ) : ZMod m) = 1 + (j : ZMod m)*p*((p : ZMod m)-1) := by
    rw [e, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have he := (eq r).symm.trans hz
  refine ⟨?_, ⟨(j : ZMod r) * (2*(p : ZMod r)-1), ?_⟩, ?_⟩
  · intro hd
    have hj := (ZMod.natCast_eq_zero_iff j r).mpr hd
    have h1 : (1 : ZMod r) = 0 := by simpa [hj] using he
    have ho := (ZMod.natCast_eq_zero_iff 1 r).mp (by simpa using h1)
    exact pr.ne_one (Nat.dvd_one.mp ho)
  · calc
      _ = ((j : ZMod r) * (2*(p : ZMod r)-1))^2 -
          4*(j : ZMod r)*(1 + (j : ZMod r)*p*((p : ZMod r)-1)) := by ring
      _ = _ := by rw [he, mul_zero, sub_zero]
  · intro hj
    have hx : r ∣ 2*p-1 := by
      apply pr.dvd_of_dvd_pow (n := 2)
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2*p), Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
      rw [hj] at he
      exact (show (2*(p : ZMod r)-1)^2 = 1 + 4*(p : ZMod r)*((p : ZMod r)-1) by ring).trans he
    have hs : ((2 : ZMod (r^2))*p-1)^2 = 0 := by
      have ht := (ZMod.natCast_eq_zero_iff ((2*p-1)^2) (r^2)).mpr
        (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_dvd_mul hx hx)
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2*p), Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] at ht
      exact ht
    have ht : ((2 : ZMod (r^2))*p-1)*((n/p : ℕ) : ZMod (r^2)) = 0 := by
      have hdiv : r^2 ∣ (2*p-1)*(n/p) := by
        rw [Nat.pow_two]
        exact Nat.mul_dvd_mul hx hc
      have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*p), Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] at hz'
      exact hz'
    have hnr : (n : ZMod (r^2)) = r := by
      have hmod : n/r ≡ 1 [MOD r] :=
        (f.cofactor r hr).trans (Nat.mod_eq_of_lt pr.one_lt).symm
      have hnr := hmod.mul_left' r
      rw [Nat.mul_div_cancel' (f.divisors r hr).2, Nat.mul_one, ← Nat.pow_two] at hnr
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hnr
    have hnp : (p : ZMod (r^2))*((n/p : ℕ) : ZMod (r^2)) = r := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (f.divisors p hp).2, hnr]
    calc
      _ = (j : ZMod (r^2)) + 8*(p*((n/p : ℕ) : ZMod (r^2))) := by rw [hnp]
      _ = 4 + (j : ZMod (r^2))*((2 : ZMod (r^2))*p-1)^2 +
          4*((2 : ZMod (r^2))*p-1)*((n/p : ℕ) : ZMod (r^2)) := by
        rw [eq]; ring
      _ = 4 := by rw [hs, mul_zero, mul_assoc 4, ht, mul_zero, add_zero, add_zero]

/-- Every prime divisor admits a positive quotient passing every other
prime divisor's modular tests. -/
theorem quotient {n p : ℕ} (h : IsGiugaCounterexample n) (hp : p ∈ n.primeFactors) :
    ∃ j : ℕ, 0 < j ∧ n/p = 1 + j*p*(p-1) ∧
      ∀ r ∈ n.primeFactors, r ≠ p → Pass j r := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hn := h.1
  have hpos := pp.two_le
  have hh : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) pp.pos
  obtain ⟨hC,hG⟩ := (giuga_iff_carmichael_and_giuga h.1 h.2.1).mp h
  have hc : Nat.Coprime p (p-1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ p)).mpr (by simp)
  obtain ⟨j,hj⟩ := hc.mul_dvd_of_dvd_of_dvd (hG p pp hd) (hC p pp hd)
  have he : n/p = 1 + j*p*(p-1) := by
    rw [show j*p*(p-1) = p*(p-1)*j by ac_rfl]
    omega
  refine ⟨j, ?_, he, fun r hr hne =>
    test (Second.primeInputs h).1 (Finset.mem_toList.mpr hp) (Finset.mem_toList.mpr hr) hne he⟩
  by_contra hz
  have hz' : j = 0 := by omega
  have h1 : n/p = 1 := by simpa [hz'] using he
  have hp' := Nat.mul_div_cancel' hd
  rw [h1, Nat.mul_one] at hp'
  exact h.2.1 (hp' ▸ pp)

private theorem size_bits {ps : List ℕ} (h : ∀ p ∈ ps, 2 ≤ p) :
    2 ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, List.prod_cons]
    exact Nat.mul_le_mul hp (ih ht)

/-- The exclusion proved by power_sum_excludesSmall in AppendixCSieveFinal.lean. -/
def ExcludesSmall (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, 10^9 < p → ∀ j : ℕ, 0 < j → j ≤ 10^9 →
    (∀ r ∈ n.primeFactors, r ≠ p → Pass j r) → False

/-- Integer formulation of the strict upper bound on the largest prime,
conditional on the independent small-quotient exclusion. -/
theorem cube_of_exclusion {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10^235699) (scan : ExcludesSmall n) :
    ∀ p ∈ n.primeFactors, 10^9 * p^3 < n := by
  intro p hp
  by_cases hb : 10^9 < p
  · obtain ⟨j, hj, he, ht⟩ := quotient h hp
    have hi : 10^9 < j := Nat.lt_of_not_ge (fun hk => scan p hp hb j hj hk ht)
    have hh : 10^9 * p ≤ j * (p-1) := by
      have hz := Nat.mul_le_mul_right (p-1) (show 1000000001 ≤ j from hi)
      have hv : 10^9 * p + (p-1) = 10^9 * (p-1) + 10^9 + (p-1) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      omega
    calc
      _ = (10^9 * p) * p^2 := by ring
      _ ≤ j * (p-1) * p^2 := Nat.mul_le_mul_right _ hh
      _ < p + j * (p-1) * p^2 := Nat.lt_add_of_pos_left (by omega)
      _ = p * (1 + j*p*(p-1)) := by ring
      _ = n := by rw [← he, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
  · have f := (Second.primeInputs h).1
    have hk : 1587 ≤ n.primeFactors.toList.length :=
      Nat.le_trans (power_sum_1587 h hd hu) (List.length_filter_le _ _)
    have ht := size_bits (ps := n.primeFactors.toList) (fun q hq => (f.prime q hq).1)
    rw [f.product] at ht
    calc
      _ ≤ 10^9 * (10^9)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ < 2^1587 := by decide +kernel
      _ ≤ 2^n.primeFactors.toList.length := Nat.pow_le_pow_right (by decide) hk
      _ ≤ n := ht

end Giuga.AppendixC

#print axioms Giuga.AppendixC.quotient
#print axioms Giuga.AppendixC.cube_of_exclusion
