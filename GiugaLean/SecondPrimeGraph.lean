import SecondPrimeWindow
import Graph
import Average
import Polynomial

/-!
Directly compare the sum of the vertex charges with the payments for
the three independent credits. This argument uses a 117-bit remainder
throughout and never needs a lower bound for the product of the tail.
-/
namespace Giuga.Second
open Product

variable {n : Nat} {ps : List Nat} {w : Weights} {d : Design}

private theorem residues (h : Local.Factors n ps) : Average.LocalConditions ps n := by
  refine ⟨h.pos, ?_, ?_⟩
  · intro p hp
    have hd := (h.divisors p hp).2
    rw [← Nat.mul_div_cancel' hd, Nat.pow_two, Nat.mul_mod_mul_left, h.cofactor p hp]
    have hlt : 1 < p := (h.prime p hp).1
    simpa only [Nat.mul_one, Nat.mod_eq_of_lt hlt] using (Nat.mul_mod_mul_left p 1 p).symm
  · intro p hp
    have hn := h.pos
    calc
      _ = (1 + (n-1)) % (p-1) := by rw [Nat.add_sub_of_le hn]
      _ = _ := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (h.predecessor p hp), Nat.add_zero, Nat.mod_mod]

private theorem factorLog {scale : Nat} (xs : List Nat) (f : Nat → Nat)
    (hu : ∀ p ∈ xs, p ≤ 740000 → p^scale ≤ 2 ^ f p) :
    xs.prod ^ scale ≤ 2 ^ total (low xs) f * (tail xs).prod ^ scale := by
  induction xs with
  | nil => simp [low, tail]
  | cons p xs ih =>
    have prev := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.mul_pow]
    by_cases sm : p ≤ 740000
    · apply Nat.le_trans (Nat.mul_le_mul (hu p List.mem_cons_self sm) prev)
      simp [low, tail, sm, Nat.not_lt_of_le sm, Nat.pow_add, Nat.mul_assoc]
    · apply Nat.le_trans (Nat.mul_le_mul_left (p^scale) prev)
      simp [low, tail, sm, Nat.lt_of_not_ge sm, Nat.mul_pow, Nat.mul_left_comm]

/-- Convert a credit bound into a linear inequality, measuring n^D in bits. -/
private theorem creditBits {a b x t r : Nat} (h : 2^a ≤ 2^b * x^r) (hx : x ≤ 2^t) :
    a ≤ b + r*t := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [Nat.pow_add, Nat.mul_comm r t, Nat.pow_mul]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))

private theorem payments {x y z t : Nat}
    (h₀ : x ≤ d.h₀ + d.degree * t) (h₁ : y ≤ d.h₁ + d.degree * t)
    (hc : 2*z ≤ d.k + t) :
    d.alpha*x + d.beta*y + 2*d.mu*z ≤ d.cost + d.coeff*t := by
  calc
    _ = d.alpha*x + d.beta*y + d.mu*(2*z) := by ac_rfl
    _ ≤ d.alpha*(d.h₀ + d.degree*t) + d.beta*(d.h₁ + d.degree*t) + d.mu*(d.k + t) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₀) (Nat.mul_le_mul_left _ h₁))
        (Nat.mul_le_mul_left _ hc)
    _ = _ := by
      simp only [Design.cost, Design.coeff, Nat.mul_add, Nat.add_mul]
      ac_rfl

/-- Add the vertex inequalities directly. An edge contributes at most
once. The spent charges and the credits have matching log coefficients. -/
private theorem chargeBound {xs : List Nat} (hg : Graph.Checked d w)
    (hn : xs.Nodup) (hnorm : Normal xs) (cover : ∀ p ∈ xs, p ∈ w.pool)
    (pay : d.alpha * total xs w.g₀ + d.beta * total xs w.g₁ + 2*d.mu * total xs w.crt ≤
      d.cost + d.coeff * (total xs w.upper + 117 * D)) :
    2 * total xs recip ≤ d.numerator + 2 * d.coeff * (117 * D) := by
  have vertices := total_le (fun p hp => hg.vertex p (cover p hp))
  simp only [total_mul, total_add] at vertices
  have edges := incident_bound hn hnorm hg.edges
  have spare := total_subset w.spare hn cover
  have budget := hg.budget
  rw [Nat.mul_add d.coeff] at pay
  rw [Nat.mul_assoc 2 d.coeff]
  omega

/-- Each polynomial is used through its own upper bound at the selected
degree. The graph and CRT inputs apply to either size regime. -/
theorem corePressure (h : Local.Factors n ps) (hr : n < total ps (fun p => n/p))
    (hc : Interval.Core ps) (ht : (tail ps).prod < 2 ^ 117)
    (hg : Graph.Checked d w) (hf : ∃ rows as lg, Average.Tables d w rows as lg)
    (poly : ∀ xs, Polynomial.Local xs n → (∀ p ∈ xs, p ∈ w.pool) →
      2 ^ total xs w.g₀ ≤ 2 ^ d.h₀ * (n^D)^d.degree ∧
      2 ^ total xs w.g₁ ≤ 2 ^ d.h₁ * (n^D)^d.degree)
    (budget : 740000 * (d.numerator + 2 * d.coeff * (117 * D)) ≤ 739991 * (2 * unit)) :
    9 < (tail ps).length := by
  have sub : ∀ p ∈ low ps, p ∈ ps := fun _ hp => (List.mem_filter.mp hp).1
  have cover : ∀ p ∈ low ps, p ∈ w.pool := fun p hp =>
    hg.cover h hc p (sub p hp) (of_decide_eq_true (List.mem_filter.mp hp).2)
  have size : n^D ≤ 2 ^ (total (low ps) w.upper + 117 * D) := by
    rw [← h.product, Nat.pow_add, Nat.pow_mul]
    exact Nat.le_trans (factorLog ps w.upper (fun p hp hl => hg.upper p (hg.cover h hc p hp hl)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt ht) D))
  have distinct : (low ps).Nodup := h.nodup.sublist List.filter_sublist
  have normal : Normal (low ps) := fun p hp q hq => h.compat p (sub p hp) q (sub q hq)
  have loc := residues h
  obtain ⟨rows, layers, lg, tables⟩ := hf
  have crt := Average.aggregate tables loc distinct sub cover
  have cb : 2 * total (low ps) w.crt ≤ d.k + (total (low ps) w.upper + 117 * D) := by
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    rw [Nat.pow_add]
    exact Nat.le_trans crt (Nat.mul_le_mul_left _ size)
  obtain ⟨p₀, p₁⟩ := poly (low ps)
    ⟨distinct, normal, fun p hp => loc.square p (sub p hp), fun p hp => loc.pred p (sub p hp)⟩
    cover
  have pay := payments (d := d) (creditBits p₀ size) (creditBits p₁ size) cb
  have cost := chargeBound hg distinct normal cover pay
  have cap : 740000 * total (low ps) recip ≤ 739991 * unit := by omega
  have := pressure h hr (a := unit) (k := 739991) (by decide) cap
  omega

end Giuga.Second
