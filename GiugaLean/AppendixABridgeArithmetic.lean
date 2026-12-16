import AppendixAProducts
import SecondCountSplit
import Mathlib.Data.Nat.ModEq

/-!
The common product and its predecessor lcm in Appendix A.
Splitting the cofactor sums at the common list proves the congruence
modulo its whole product at once. The same modular calculation works
a second time with the product itself in place of its cofactor sum.
-/

namespace Giuga.AppendixA
open Giuga.Second

/-- Universal property of the predecessor lcm, including its initial value. -/
theorem extend_dvd_iff (a : ℕ) (xs : List ℕ) (b : ℕ) :
    extend a xs ∣ b ↔ a ∣ b ∧ ∀ p ∈ xs, p - 1 ∣ b := by
  induction xs generalizing a with
  | nil => simp [extend]
  | cons p ps ih =>
    change extend (Nat.lcm a (p - 1)) ps ∣ b ↔ _
    rw [ih, Nat.lcm_dvd_iff, List.forall_mem_cons, and_assoc]

/-- Adding the omitted factors restores the original lcm in any order. -/
theorem extend_partition {C M G : List ℕ} (h : (C ++ M).Perm G) :
    extend (extend 1 C) M = extend 1 G := by
  have eq (b : ℕ) : extend (extend 1 C) M ∣ b ↔ extend 1 G ∣ b := by
    rw [extend_dvd_iff, extend_dvd_iff, extend_dvd_iff, and_assoc,
      ← List.forall_mem_append]
    exact and_congr_right fun _ =>
      ⟨fun f p hp => f p (h.mem_iff.mpr hp), fun f p hp => f p (h.mem_iff.mp hp)⟩
  exact Nat.dvd_antisymm ((eq _).mpr (Nat.dvd_refl _)) ((eq _).mp (Nat.dvd_refl _))

/-- The contribution from the second list vanishes modulo the first product. -/
private theorem total_residue {C A : List ℕ} {d : ℕ}
    (h : total (C ++ A) = C.prod * A.prod + d) :
    total C * A.prod ≡ d [MOD C.prod] := by
  rw [total_join] at h
  apply (Nat.add_modulus_mul_modEq_iff (b := total A)).mp
  rw [h]
  exact Nat.ModEq.modulus_mul_add

private theorem residue_one {a m : ℕ} (h : a % m = 1) : a ≡ 1 [MOD m] := by
  have e := Nat.mod_modEq a m
  rw [h] at e
  exact e.symm

/-- If xU and zy have residue one and xV has residue y, then zV and U agree. -/
private theorem transport {m x y z U V : ℕ}
    (hu : x * U ≡ 1 [MOD m]) (hv : x * V ≡ y [MOD m])
    (hi : z * y ≡ 1 [MOD m]) : z * V ≡ U [MOD m] := by
  calc
    z * V = 1 * (z * V) := (Nat.one_mul _).symm
    _ ≡ (x * U) * (z * V) [MOD m] := hu.symm.mul_right _
    _ = z * (x * V) * U := by ac_rfl
    _ ≡ 1 * U [MOD m] := ((hv.mul_left z).trans hi).mul_right _
    _ = U := Nat.one_mul _

/-- Combine the two residues. The relation H U ≡ 1 modulo l also proves
that the two moduli are coprime. No test on the reference primes is needed. -/
theorem common_congruence {C R M : List ℕ} {n g d z l L : ℕ}
    (hn : C.prod * R.prod = n) (hg : C.prod * M.prod = g)
    (hs : total (C ++ R) = n + 1) (ht : total (C ++ M) = g + d)
    (hpos : 1 ≤ n) (hp : l ∣ n - 1) (hl : l ∣ L)
    (hd : z * d % g = 1) (hz : z * g % L = 1) :
    ((C.prod * l : ℕ) : ℤ) ∣ (R.prod : ℤ) - (z : ℤ) * M.prod := by
  have hH : C.prod ∣ g := ⟨M.prod, hg.symm⟩
  have first : z * M.prod ≡ R.prod [MOD C.prod] :=
    transport (total_residue (hn ▸ hs : total (C ++ R) = C.prod * R.prod + 1))
      (total_residue (hg ▸ ht : total (C ++ M) = C.prod * M.prod + d))
      ((residue_one hd).of_dvd hH)
  have hu : C.prod * R.prod ≡ 1 [MOD l] := by
    rw [hn]
    exact ((Nat.modEq_iff_dvd' hpos).mpr hp).symm
  have second : z * M.prod ≡ R.prod [MOD l] :=
    transport hu (by rw [hg] : C.prod * M.prod ≡ g [MOD l]) ((residue_one hz).of_dvd hl)
  have co := Nat.coprime_of_mul_modEq_one R.prod hu
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨first, second⟩
  simpa only [Int.natCast_mul] using h.dvd

end Giuga.AppendixA
