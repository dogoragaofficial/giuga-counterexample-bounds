import Heights

/-!
The reduced coefficients and both height tests in Heights are kernel-checked.
The exhaustive residue scans below use native_decide, so their two results
depend on Lean's native computation mechanism and compiler.
-/
namespace Giuga.Heights
open Giuga.Polynomial

private theorem residue (cs : List Int) (n m : Int) :
    eval cs n % m = eval (cs.map (fun c => c % m)) n % m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, eval, eval, Int.add_emod, Int.add_emod (c % m) (n * eval (List.map _ cs) n),
        Int.emod_emod, Int.mul_emod, Int.mul_emod n (eval (List.map _ cs) n), ih]

private def check (cs : List Int) (m : Nat) : Bool :=
  (List.range m).all (fun i => eval cs i % (m : Int) != 0)

private theorem checked {cs rs : List Int} {m : Nat}
    (hred : cs.map (fun c => c % (m : Int)) = rs)
    (ht : check rs m = true) :
    ∀ i : Nat, i < m → eval cs i % (m : Int) ≠ 0 := by
  intro i hi
  rw [residue, hred]
  exact bne_iff_ne.mp (List.all_eq_true.mp ht i (List.mem_range.mpr hi))

theorem noRoot0 : ∀ i : Nat, i < 2000081 → eval F0 i % (2000081 : Int) ≠ 0 := by
  apply checked (rs := rem0) reduced0
  native_decide

theorem noRoot1 : ∀ i : Nat, i < 2000029 → eval F1 i % (2000029 : Int) ≠ 0 := by
  apply checked (rs := rem1) reduced1
  native_decide

end Giuga.Heights

