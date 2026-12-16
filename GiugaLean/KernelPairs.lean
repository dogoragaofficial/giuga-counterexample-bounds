import Tables

/-!
Coprimality of both rule tables, by reduction in Lean's kernel.
The product invariant and its proof are adapted from TableTests.lean.
No precomputed list of primes or primality oracle is used.
-/
namespace Giuga.Strengthened
open Giuga.Polynomial Giuga.Heights
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def pairCheck : List Rule → Nat → Bool
  | [], _ => true
  | w :: ws, a =>
    if Nat.gcd w.r a = 1 then pairCheck ws (a * w.r) else false

private theorem pairSound {ws : List Rule} {a : Nat} (h : pairCheck ws a = true) :
    (∀ w ∈ ws, Nat.Coprime w.r a) ∧ ws.Pairwise (fun i j => Nat.Coprime i.r j.r) := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    rw [pairCheck] at h
    split at h
    · rename_i he
      obtain ⟨hl, hr⟩ := ih h
      constructor
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact he
        · exact (Nat.coprime_mul_iff_right.mp (hl v hv)).1
      · exact List.pairwise_cons.mpr
          ⟨fun v hv => (Nat.coprime_mul_iff_right.mp (hl v hv)).2.symm, hr⟩
    · cases h

theorem coprime0 : ws0.Pairwise (fun a b => Nat.Coprime a.r b.r) :=
  (pairSound (a := 1) (ws := ws0) (by decide +kernel)).2

theorem coprime1 : ws1.Pairwise (fun a b => Nat.Coprime a.r b.r) :=
  (pairSound (a := 1) (ws := ws1) (by decide +kernel)).2

end Giuga.Strengthened

#print axioms Giuga.Strengthened.coprime0
#print axioms Giuga.Strengthened.coprime1
