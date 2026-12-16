import AppendixCQuotient
import AppendixCScanCore

/-!
For each modulus, prepare a bit for every square residue. Only the implication
from the necessary modular conditions to a true bit is needed. The first
filter drops the exceptional lift condition, which is restored afterwards.
-/
namespace Giuga.AppendixC.Sieve
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

private theorem marked {r i k : Nat} (hi : i < k) :
    (mark r k).testBit ((i*i)%r) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [mark, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i = k
    · subst i
      right
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    · exact Or.inl (ih (by omega))

theorem weak_periodic {u v : Nat} (s : Screen) (h : u % s.r = v % s.r) :
    weak s u = weak s v := by
  unfold weak
  rw [h]

theorem weak_sound {r j : Nat} (h : Pass j r) : weak (prepare r) j = true := by
  unfold weak prepare
  dsimp only
  split
  · rfl
  · rename_i h5
    have : NeZero r := ⟨by omega⟩
    obtain ⟨hn, ⟨x, hx⟩, _⟩ := h
    have hr : j % r ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
    have eq : ((j % r) * (j % r + r - 4)) % r = (x.val*x.val) % r := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_mul, Nat.cast_sub (show 4 ≤ j % r + r by omega),
          Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero,
          Nat.cast_ofNat, Nat.cast_mul, ZMod.natCast_zmod_val, ← pow_two]
      exact hx
    rw [Bool.and_eq_true, bne_iff_ne, eq]
    exact ⟨hr, marked (ZMod.val_lt x)⟩

theorem accept_sound {r j : Nat} (h : Pass j r) : accept (prepare r) j = true := by
  rw [accept, weak_sound h, Bool.true_and]
  simp only [prepare, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  by_cases h5 : r < 5
  · exact Or.inl (Or.inl (decide_eq_true h5))
  by_cases ha : j % r = 4
  · right
    have hj : (j : ZMod r) = 4 := by
      rw [← ZMod.natCast_mod j r, ha, Nat.cast_ofNat]
    have hl : ((j+8*r : ℕ) : ZMod (r^2)) = (4 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      exact h.2.2 hj
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hl
    have hsq : 4 < r^2 := by nlinarith
    rwa [Nat.mod_eq_of_lt hsq, pow_two] at hh
  · exact Or.inl (Or.inr ha)

end Giuga.AppendixC.Sieve
#print axioms Giuga.AppendixC.Sieve.accept_sound
