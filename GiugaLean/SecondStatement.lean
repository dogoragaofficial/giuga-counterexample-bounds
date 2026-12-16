import Giuga.Defs

/-!
Two changes of formulation for Giuga's conjecture. This file depends only on
the definitions layer. It does not import either numerical bound.
-/

namespace Giuga.Second

/-- A composite candidate whose power sum is minus one in the residue ring. -/
def ClassicalCase (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n ∧
    (∑ k ∈ Finset.range n, (k : ZMod n) ^ (n - 1)) = -1

/-- The extra term at zero vanishes for `1 < n`. Casting the natural sum
into `ZMod n` turns the residue `n - 1` into `-1`. -/
theorem classical_iff (n : ℕ) : ClassicalCase n ↔ IsGiugaCounterexample n := by
  have hsum (hn : 1 < n) :
      (∑ k ∈ Finset.range n, (k : ZMod n) ^ (n - 1)) = -1 ↔
      (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n] := by
    have hpos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
    have he : n - 1 ≠ 0 := by omega
    rw [sum_Ico_one_eq_sum_range (f := fun k : ℕ => k ^ (n - 1)) hpos (zero_pow he),
      ← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_sub hn.le, ZMod.natCast_self,
      Nat.cast_one, zero_sub]
  constructor
  · rintro ⟨hn, hc, h⟩
    exact ⟨hn, hc, (hsum hn).mp h⟩
  · rintro ⟨hn, hc, h⟩
    exact ⟨hn, hc, (hsum hn).mpr h⟩

/-- The set of distinct prime factors has a largest member at least 740189.
The nonemptiness witness rules out an empty set without choosing a default. -/
def MaxBound (n : ℕ) : Prop :=
  ∃ h : n.primeFactors.Nonempty, 740189 ≤ n.primeFactors.max' h

/-- For nonzero `n`, the maximum meets the cutoff exactly when a prime
divisor does. We need `hn` only to put such a divisor into `primeFactors`. -/
theorem max_iff (n : ℕ) (hn : n ≠ 0) :
    MaxBound n ↔ ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p := by
  constructor
  · rintro ⟨hne, hmax⟩
    have hm := Finset.max'_mem n.primeFactors hne
    exact ⟨n.primeFactors.max' hne, Nat.prime_of_mem_primeFactors hm,
      Nat.dvd_of_mem_primeFactors hm, hmax⟩
  · rintro ⟨p, hp, hd, hle⟩
    have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
    exact ⟨⟨p, hm⟩, hle.trans (Finset.le_max' n.primeFactors p hm)⟩

end Giuga.Second

#print axioms Giuga.Second.classical_iff
#print axioms Giuga.Second.max_iff
