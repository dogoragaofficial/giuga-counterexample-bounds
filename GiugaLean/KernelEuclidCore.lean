import Euclid

/-!
A short block of continued-fraction digits is represented by a nonnegative
2 × 2 matrix.  The four entry comparisons and determinant ±1 let us recover
the Euclidean divisions *in the proof*.  A concrete certificate needs only
the entries, with the largest one bounded by the allowed quotient.
-/
namespace Giuga.Euclid.Kernel

/-- A nonterminal Euclidean pair that can safely receive another digit. -/
def State (A x y : Nat) : Prop := 0 < y ∧ y < x ∧ Good A x y

theorem terminal {A q : Nat} (hq : 1 < q) (hb : q ≤ A) : State A q 1 :=
  ⟨Nat.zero_lt_one, hq, .step Nat.zero_lt_one (Nat.le_of_lt hq)
    (by simpa only [Nat.div_one] using hb) (by rw [Nat.mod_one]; exact .stop)⟩

private theorem prepend {A q x y : Nat} (hq : 0 < q) (hb : q ≤ A)
    (h : State A x y) : State A (q*x+y) x := by
  obtain ⟨hy, hlt, hg⟩ := h
  have hx := Nat.lt_trans hy hlt
  have hnew := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left x hq)
    (Nat.lt_add_of_pos_right (n := q*x) hy)
  refine ⟨hx, hnew, .step hx (Nat.le_of_lt hnew) ?_ ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hx, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact hb
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    exact hg

/-- If the multiplier is at least two, a slack of one does not affect the
comparison between multiples. -/
private theorem cancel_one {c k l : Nat} (hc : 1 < c)
    (h : c*k ≤ c*l + 1) : k ≤ l := by
  by_cases hn : k ≤ l
  · exact hn
  have hm := Nat.mul_le_mul_left c (show l+1 ≤ k by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- Each such matrix acts as a block of positive quotients bounded by A.
For c > 1, strip the first quotient q = a / c.  The determinant controls
the second column of the remaining matrix without any division by d. -/
theorem matrix_sound {A a b c d : Nat} (ha : a ≤ A)
    (hba : b ≤ a) (hca : c ≤ a) (hdb : d ≤ b) (hdc : d ≤ c)
    (det : a*d + 1 = c*b ∨ a*d = c*b + 1) :
    ∀ {x y : Nat}, State A x y → State A (a*x + b*y) (c*x + d*y) := by
  induction c using Nat.strongRecOn generalizing a b d with
  | ind c ih =>
    intro x y hxy
    by_cases hz : c = 0
    · have hd : d = 0 := by omega
      simp [hz, hd] at det
    by_cases ho : c = 1
    · subst c
      rcases (show d = 0 ∨ d = 1 by omega) with hd | hd
      · subst d
        simp only [Nat.mul_zero, Nat.one_mul] at det
        have hb : b = 1 := by omega
        subst b
        simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using
          prepend (q := a) hca ha hxy
      · subst d
        simp only [Nat.mul_one, Nat.one_mul] at det
        have hab : a = b+1 := by omega
        have h := prepend (q := b) hdb (Nat.le_trans hba ha)
          (prepend (q := 1) Nat.zero_lt_one (Nat.le_trans hca ha) hxy)
        rw [hab]
        simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using h
    have hc : 1 < c := by omega
    let q := a / c
    let r := a % c
    have hq : 0 < q := Nat.div_pos hca (by omega)
    have hA : q ≤ A := Nat.le_trans (Nat.div_le_self _ _) ha
    have hr : r < c := Nat.mod_lt _ (by omega)
    have he : c*q + r = a := Nat.div_add_mod _ _
    have hqd : q*d ≤ b := by
      apply cancel_one hc
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right d (show c*q ≤ a by omega)) (by omega)
    let s := b - q*d
    have hf : q*d + s = b := Nat.add_sub_of_le hqd
    have e₁ : a*d = c*(q*d) + r*d := by rw [← he, Nat.add_mul, Nat.mul_assoc]
    have e₂ : c*b = c*(q*d) + c*s := by rw [← hf, Nat.mul_add]
    have det' : c*s + 1 = r*d ∨ c*s = r*d + 1 := by omega
    have hsd : s ≤ d := by
      apply cancel_one hc
      have := Nat.mul_le_mul_right d (Nat.le_of_lt hr)
      omega
    have hsr : s ≤ r := by
      apply cancel_one hc
      have h := Nat.mul_le_mul_left r hdc
      rw [Nat.mul_comm r c] at h
      omega
    have h := prepend hq hA (ih r hr (Nat.le_trans hca ha) hdc
      (Nat.le_of_lt hr) hsd hsr det' hxy)
    rw [← he, ← hf]
    rw [show (c*q + r)*x + (q*d + s)*y = q*(c*x + d*y) + (r*x + s*y) by grind only]
    exact h

#print axioms Giuga.Euclid.Kernel.matrix_sound
#print axioms Giuga.Euclid.Kernel.terminal

end Giuga.Euclid.Kernel
