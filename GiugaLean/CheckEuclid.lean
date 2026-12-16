import Euclid
namespace Giuga.Euclid

/-- Fail into the absorbing pair (0,0) on any excessive quotient. -/
def step (A : Nat) (s : Nat × Nat) : Nat × Nat :=
  if s.2 = 0 then s
  else if s.1 / s.2 ≤ A then (s.2, s.1 % s.2) else (0,0)

/-- Balanced iteration keeps the evaluation stack shallow. -/
def run (A : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => step A s
  | k+1, s => run A k (run A k s)

private theorem sound (A k : Nat) (s : Nat × Nat) (h : s.2 ≤ s.1)
    (cert : Good A (run A k s).1 (run A k s).2) : Good A s.1 s.2 := by
  induction k generalizing s with
  | zero =>
    simp only [run, step] at cert
    split at cert
    · exact cert
    · next hn =>
      split at cert
      · next hb => exact .step (Nat.pos_of_ne_zero hn) h hb cert
      · change Good A 0 0 at cert
        cases cert with
        | step hy _ _ _ => omega
  | succ k ih =>
    apply ih s h
    apply ih
    · clear cert ih
      induction k generalizing s with
      | zero =>
        simp only [run, step]
        split
        · exact h
        · next hn =>
          split
          · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))
          · exact Nat.le_refl _
      | succ k ih =>
        rw [run]
        exact ih _ (ih _ h)
    · exact cert

theorem of_check {A x y k : Nat} (h : y ≤ x) (ok : run A k (x,y) = (1,0)) :
    Good A x y := by
  apply sound A k (x,y) h
  rw [ok]
  exact .stop

theorem block {A x y k x' y' : Nat} (h : y ≤ x)
    (ok : run A k (x,y) = (x',y')) (final : Good A x' y') : Good A x y := by
  apply sound A k (x,y) h
  rw [ok]
  exact final
end Giuga.Euclid
