import Std
/-!
A denominator-cleared approximation theorem shared by the two arguments.
Keeping the signed coefficients in the Euclidean algorithm avoids any reliance
on a numerical approximation to a real number or on convergence of fractions.
-/
namespace Giuga.Euclid

/-- Descending Euclidean divisions, ending in gcd 1. -/
inductive Good (A : Nat) : Nat → Nat → Prop where
  | stop : Good A 1 0
  | step {x y : Nat} (hy : 0 < y) (hle : y ≤ x) (hb : x / y ≤ A)
      (next : Good A y (x % y)) : Good A x y

/-- At the first denominator past twice z, or at the last division, the
integer coefficient i cannot vanish. This supplies a quantitative separation. -/
private theorem separate {a z u v x y C : Nat} {i j : Int}
    (hu : u ≤ 2 * z * C) (hz : 0 < z) (hzu : z < u)
    (hsmall : 2 * z * y < a)
    (ha : a = u * x + v * y)
    (hrep : (z : Int) = (u : Int) * j + (v : Int) * i) :
    a < 4 * C * z * (i * (x : Int) - j * (y : Int)).natAbs := by
  have hi : i ≠ 0 := by
    intro he
    rw [he, Int.mul_zero, Int.add_zero] at hrep
    have hz' := congrArg Int.natAbs hrep
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hz'
    by_cases hj : j.natAbs = 0
    · simp [hj] at hz'
      omega
    · have h := Nat.le_mul_of_pos_right u (Nat.pos_of_ne_zero hj)
      omega
  have ht : i * (a : Int) = (u : Int) * (i * (x : Int) - j * (y : Int)) +
      (z : Int) * (y : Int) := by
    rw [ha, hrep]
    simp only [Int.natCast_add, Int.natCast_mul]
    grind only
  have hl := Int.natAbs_add_le ((u : Int) * (i * (x : Int) - j * (y : Int)))
      ((z : Int) * (y : Int))
  rw [← ht, Int.natAbs_mul, Int.natAbs_mul (u : Int), Int.natAbs_mul (z : Int),
    Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at hl
  have hl' := Nat.le_trans (Nat.le_mul_of_pos_left a (Int.natAbs_pos.mpr hi)) hl
  have hu' := Nat.mul_le_mul_right (i * (x : Int) - j * (y : Int)).natAbs hu
  rw [Nat.mul_assoc 2 z y] at hsmall
  rw [show 4 * C * z = 2 * (2 * z * C) by grind only, Nat.mul_assoc 2]
  omega

private theorem descent {A x y a z : Nat} (cert : Good A x y)
    (hz : 0 < z) (hza : z < a) (u v : Nat) (i j : Int)
    (hxy : y ≤ x) (hu : u ≤ 2 * z * (A+1)) (hv : v ≤ u)
    (ha : a = u * x + v * y)
    (hrep : (z : Int) = (u : Int) * j + (v : Int) * i) :
    a < 4 * (A+1) * z * (i * (x : Int) - j * (y : Int)).natAbs := by
  induction cert generalizing u v i j with
  | stop =>
    apply separate hu hz _ _ ha hrep
    · simp at ha
      omega
    · simp
      omega
  | @step x y hy hle hb next ih =>
    by_cases h : 2*z < u
    · apply separate hu hz (by omega) _ ha hrep
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hy)
        (Nat.le_trans (Nat.mul_le_mul_left u hxy) (ha ▸ Nat.le_add_right _ _))
    · have hq : 1 ≤ x / y := (Nat.le_div_iff_mul_le hy).mpr (by simpa)
      have hd := Nat.div_add_mod x y
      have hdi := congrArg Int.ofNat hd
      change ((y * (x / y) + x % y : Nat) : Int) = (x : Int) at hdi
      simp only [Int.natCast_add, Int.natCast_mul] at hdi
      have ha' : a = (u * (x/y) + v) * y + u * (x%y) := by
        calc
          _ = u * (y * (x/y) + x%y) + v*y := by rw [hd]; exact ha
          _ = _ := by grind only
      have hu' : u * (x/y) + v ≤ 2*z*(A+1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add (Nat.mul_le_mul (by omega) hb) (by omega)
      have hv' : u ≤ u * (x/y) + v :=
        Nat.le_trans (Nat.le_mul_of_pos_right _ hq) (Nat.le_add_right _ _)
      have hrep' : (z : Int) = ((u * (x/y) + v : Nat) : Int) * i +
          (u : Int) * (j - i * ((x/y : Nat) : Int)) := by
        rw [hrep, Int.natCast_add, Int.natCast_mul]
        grind only
      have he : (j - i * ((x/y : Nat) : Int)) * (y : Int) - i * ((x%y : Nat) : Int)
          = -(i * (x : Int) - j * (y : Int)) := by
        calc
          _ = -(i * ((y : Int) * ((x/y : Nat) : Int) + ((x%y : Nat) : Int)) -
                  j * (y : Int)) := by grind only
          _ = _ := by rw [hdi]
      have hh := ih _ _ _ _ (Nat.le_of_lt (Nat.mod_lt x hy)) hu' hv' ha' hrep'
      rw [he, Int.natAbs_neg] at hh
      exact hh

/-- Equation (5), multiplied through by the denominator. -/
theorem distance {A a b C : Nat} (cert : Good A a b) (hba : b ≤ a)
    (hc : 4 * (A + 1) ≤ C) (z : Nat) (j : Int) (hz : 0 < z) (hza : z < a) :
    a < C * z * (j * (a : Int) - (z : Int) * (b : Int)).natAbs := by
  have h := descent cert hz hza 1 0 j (z : Int) hba
    (by exact Nat.mul_pos (by omega) (by omega)) (by decide) (by simp) (by simp)
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

end Giuga.Euclid
