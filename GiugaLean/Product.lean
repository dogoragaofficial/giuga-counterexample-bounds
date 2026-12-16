import Std

/-!
The product estimate at 740000. All logarithmic conditions in the input are
written as integer powers. A unit here is 1/(65536 * 1023 * 10000) of a bit.

The graph argument uses *residual* capacities after charging the edges. This
avoids any appeal to optimality of the flow or to floating point arithmetic.
-/
namespace Giuga.Product

def low (ps : List Nat) := ps.filter (fun p => p ≤ 740000)
def tail (ps : List Nat) := ps.filter (fun p => 740000 < p)
def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

@[simp] theorem total_nil {α} (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons {α} (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_zero (ps : List Nat) : total ps (fun _ => 0) = 0 := by
  induction ps <;> simp [*]

theorem total_le {α} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem total_add {α} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_mul {α} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih, Nat.mul_add]

private theorem total_erase (f : Nat → Nat) {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    total xs f = f x + total (xs.erase x) f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases h : a = x
    · subst a; simp
    · have h' : x ∈ xs := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      simp [h, ih h', Nat.add_left_comm]

theorem total_subset (f : Nat → Nat) {xs ys : List Nat} (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, hx⟩ := List.nodup_cons.mp hnd
    rw [total_cons, total_erase f (hsub a (by simp))]
    apply Nat.add_le_add_left
    apply ih hx
    intro x h
    have hne : x ≠ a := fun e => ha (e ▸ h)
    exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [h]))

def Normal (ps : List Nat) :=
  ∀ p ∈ ps, ∀ q ∈ ps, p < q → (q-1) % p ≠ 0

structure Edge where
  p : Nat
  q : Nat
  price : Nat

def Edge.valid (e : Edge) : Prop := e.p < e.q ∧ (e.q - 1) % e.p = 0
def Edge.charge (e : Edge) (x : Nat) : Nat := if x = e.p ∨ x = e.q then e.price else 0
def incident (es : List Edge) (x : Nat) : Nat := total es (fun e => e.charge x)

private theorem edge_bound (e : Edge) (h : e.valid) {ps : List Nat}
    (hnd : ps.Nodup) (hnorm : Normal ps) : total ps e.charge ≤ e.price := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hnd
    rw [total_cons]
    by_cases hv : p = e.p ∨ p = e.q
    · have hzero : ∀ q ∈ ps, e.charge q ≤ 0 := by
        intro q hq
        have hne : q ≠ p := fun eq => ha (eq ▸ hq)
        unfold Edge.charge
        split
        · rename_i hq'
          exfalso
          rcases hv with h1|h1 <;> rcases hq' with h2|h2
          · exact hne (h2.trans h1.symm)
          · exact hnorm e.p (by simp [h1]) e.q (by simp [← h2,hq]) h.1 h.2
          · exact hnorm e.p (by simp [← h2,hq]) e.q (by simp [h1]) h.1 h.2
          · exact hne (h2.trans h1.symm)
        · exact Nat.le_refl _
      have hz := total_le (g := fun _ => 0) hzero
      rw [total_zero] at hz
      rw [Edge.charge, ite_eq_left hv]
      omega
    · have hi := ih hb (fun x hx y hy => hnorm x (by simp [hx]) y (by simp [hy]))
      simpa only [Edge.charge, ite_eq_right hv, Nat.zero_add] using hi

/-- Each payable edge contributes at most once to a normal prime selection. -/
theorem incident_bound {ps : List Nat} (hnd : ps.Nodup) (hnorm : Normal ps)
    {es : List Edge} (hv : ∀ e ∈ es, e.valid) :
    total ps (incident es) ≤ total es Edge.price := by
  induction es with
  | nil =>
    simp only [total_nil]
    exact Nat.le_of_eq (total_zero ps)
  | cons e es ih =>
    have hstep : incident (e :: es) = fun p => e.charge p + incident es p := by
      funext x; simp [incident]
    rw [hstep, total_add, total_cons]
    exact Nat.add_le_add (edge_bound e (hv e (by simp)) hnd hnorm)
      (ih fun x hx => hv x (by simp [hx]))

theorem tail_product_lower (xs : List Nat) (h : ∀ p ∈ xs, 740000 < p) :
    740000 ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, List.prod_cons]
    exact Nat.mul_le_mul (Nat.le_of_lt (h p (by simp))) (ih fun q hq => h q (by simp [hq]))

theorem tail_cost (xs : List Nat) (n : Nat) (h : ∀ p ∈ xs, 740000 < p) :
    740000 * total xs (fun p => n/p) ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, total_cons, Nat.mul_add, Nat.succ_mul ps.length n, Nat.add_comm _ n]
    apply Nat.add_le_add _ (ih fun q hq => h q (by simp [hq]))
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (h p (by simp))))
      (Nat.mul_div_le n p)

theorem tail_bounds {ps : List Nat} (n : Nat) (hcap : (tail ps).prod ≤ 10^41) :
    740000 * total (tail ps) (fun p => n/p) ≤ 6*n ∧ (tail ps).prod < 2^137 := by
  have hp : ∀ p ∈ tail ps, 740000 < p := by
    intro p h; exact of_decide_eq_true (List.mem_filter.mp h).2
  have hlen : (tail ps).length ≤ 6 := by
    apply Nat.le_of_not_lt
    intro hex
    have hn := Nat.pow_le_pow_right (n := 740000) (by decide)
      (show 7 ≤ (tail ps).length from hex)
    exact (by decide : ¬ 740000^7 ≤ 10^41) (Nat.le_trans hn
      (Nat.le_trans (tail_product_lower _ hp) hcap))
  exact ⟨Nat.le_trans (tail_cost _ n hp) (Nat.mul_le_mul_right _ hlen),
    Nat.lt_of_le_of_lt hcap (by decide)⟩

private theorem split_sum (ps : List Nat) (f : Nat → Nat) :
    total ps f = total (low ps) f + total (tail ps) f := by
  unfold low tail
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p ≤ 740000
    · simp [h, Nat.not_lt_of_le h, ih, Nat.add_assoc]
    · simp [h, Nat.lt_of_not_ge h, ih, Nat.add_left_comm]

private theorem split_prod (ps : List Nat) : ps.prod = (low ps).prod * (tail ps).prod := by
  unfold low tail
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p ≤ 740000
    · simp [h, Nat.not_lt_of_le h, ih, Nat.mul_assoc]
    · simp [h, Nat.lt_of_not_ge h, ih, Nat.mul_left_comm]

/-- Shared integer scale (L * R * W) and reciprocal numerator (10^6 * A * L * R * W). -/
def D : Nat := 65536 * 1023 * 10000
def unit : Nat := 10^6 * 10^10 * D
def recip (p : Nat) := (unit + p - 1) / p

structure Design where
  alpha : Nat
  beta : Nat
  mu : Nat
  degree : Nat
  bits : Nat
  numerator : Nat

def small : Design := ⟨176118353, 0, 81577077, 0, 515608396,
  13407034777034876480536220160⟩
def high : Design := ⟨117395258, 50094732, 629993662, 10, 624888203,
  13408129933023418621100648182⟩

def Design.k (d : Design) := d.bits * 65536 * 10000
def Design.h₀ (d : Design) := (2312805 - d.degree * 216985) * D
def Design.h₁ (d : Design) := (2331733 - d.degree * 216985) * D
def Design.coeff (d : Design) := d.mu + d.degree * (d.alpha + d.beta)
def Design.cost (d : Design) := d.mu * d.k + d.alpha * d.h₀ + d.beta * d.h₁

/-- The nonnegative weights in a candidate-agnostic weighted graph.
The four functions return the upper logarithm, the CRT credit, and
the two polynomial credits. All are in units of 1/D of a bit. -/
structure Weights where
  upper : Nat → Nat
  crt : Nat → Nat
  g₀ : Nat → Nat
  g₁ : Nat → Nat
  spare : Nat → Nat
  pool : List Nat
  edges : List Edge

/-- Obligations for the input data. The per-vertex inequality is the
residual-capacity check in the doubled graph. For a negative optional
weight, a zero residual and no incident edge are sufficient. -/
structure Certificate (d : Design) (xs : List Nat) (n : Nat) (w : Weights) : Prop where
  cover : ∀ p ∈ xs, p ∈ w.pool
  edges : ∀ e ∈ w.edges, e.valid
  upper : ∀ p ∈ w.pool, p^D ≤ 2^(w.upper p)
  vertex : ∀ p ∈ w.pool,
    2 * (recip p + d.coeff * w.upper p) ≤
    2 * (d.alpha * w.g₀ p + d.beta * w.g₁ p + 2 * d.mu * w.crt p) +
    w.spare p + incident w.edges p
  budget : 2 * d.cost + total w.pool w.spare + total w.edges Edge.price ≤ d.numerator
  crt : 2 ^ (2 * total xs w.crt) ≤ 2 ^ d.k * n^D
  polynomial₀ : 2 ^ total xs w.g₀ ≤ 2 ^ d.h₀ * (n^D)^d.degree
  polynomial₁ : 2 ^ total xs w.g₁ ≤ 2 ^ d.h₁ * (n^D)^d.degree

/-- The certificate is needed only for the size branch containing n. -/
structure Input (ps : List Nat) (n : Nat) : Prop where
  factors : n = ps.prod
  distinct : ps.Nodup
  positive : ∀ p ∈ ps, 0 < p
  normal : Normal ps
  small_case : n ≤ 10^65319 → ∃ w, Certificate small (low ps) n w
  high_case : 10^65319 ≤ n → ∃ w, Certificate high (low ps) n w

private theorem upper_log {D : Nat} (xs : List Nat) (l : Nat → Nat)
    (hu : ∀ p ∈ xs, p^D ≤ 2^(l p)) : xs.prod^D ≤ 2^(total xs l) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, Nat.mul_pow, total_cons, Nat.pow_add]
    exact Nat.mul_le_mul (hu p (by simp)) (ih fun q hq => hu q (by simp [hq]))

private theorem full_log {ps : List Nat} {n : Nat} {d : Design} {w : Weights}
    (h : Input ps n) (c : Certificate d (low ps) n w)
    (ht : (tail ps).prod < 2^137) :
    n ^ D ≤ 2 ^ (total (low ps) w.upper + 137 * D) := by
  have huv := upper_log (low ps) w.upper (fun p hp => c.upper p (c.cover p hp))
  rw [h.factors, split_prod, Nat.mul_pow, Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul huv (Nat.pow_le_pow_left (Nat.le_of_lt ht) D)

theorem graph {xs : List Nat} {n : Nat} {d : Design} {w : Weights}
    (hnd : xs.Nodup) (hnorm : Normal xs) (c : Certificate d xs n w) :
    2 * d.cost + 2 * (total xs recip + d.coeff * total xs w.upper) ≤
      d.numerator + 2 * (d.alpha * total xs w.g₀ + d.beta * total xs w.g₁ +
        2 * d.mu * total xs w.crt) := by
  have hs := total_subset w.spare hnd c.cover
  have he := incident_bound hnd hnorm c.edges
  have hb := c.budget
  have hc := total_le (fun p hp => c.vertex p (c.cover p hp))
  simp only [total_add, total_mul] at hc
  omega

private theorem credit_exp {a b n l d : Nat} (h : 2 ^ a ≤ 2 ^ b * n ^ d)
    (hl : n ≤ 2 ^ l) : a ≤ b + l * d := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))

/-- Combine (5), both instances of (6), and the graph bound. -/
theorem weighted {xs : List Nat} {n : Nat} {d : Design} {w : Weights}
    (hnd : xs.Nodup) (hnorm : Normal xs) (c : Certificate d xs n w)
    (hl : n ^ D ≤ 2 ^ (total xs w.upper + 137 * D)) :
    2 * total xs recip ≤ d.numerator + 2 * d.coeff * (137 * D) := by
  have hg := graph hnd hnorm c
  have hc : 2 * total xs w.crt ≤ d.k + (total xs w.upper + 137 * D) := by
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    rw [Nat.pow_add]
    exact Nat.le_trans c.crt (Nat.mul_le_mul_left _ hl)
  have he := Nat.mul_le_mul_left (2 * d.mu) hc
  have ha := Nat.mul_le_mul_left (2 * d.alpha) (credit_exp c.polynomial₀ hl)
  have hb := Nat.mul_le_mul_left (2 * d.beta) (credit_exp c.polynomial₁ hl)
  simp only [Design.cost, Design.coeff, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] at hg he ha hb ⊢
  omega

private theorem scaled_recip (n : Nat) {xs : List Nat} (h : ∀ p ∈ xs, 0 < p) :
    unit * total xs (fun p => n/p) ≤ total xs recip * n := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [total_cons, total_cons, Nat.mul_add, Nat.add_mul]
    apply Nat.add_le_add _ (ih fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    have hceil : unit ≤ p * recip p := by
      unfold recip
      have hmod := Nat.mod_lt (unit + p - 1) hp
      have hsum := Nat.mod_add_div (unit + p - 1) p
      omega
    calc
      _ ≤ p * recip p * (n/p) := Nat.mul_le_mul_right _ hceil
      _ = recip p * (p * (n/p)) := by rw [Nat.mul_comm p, Nat.mul_assoc]
      _ ≤ recip p * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n p)

/-- The tail budget pays for six reciprocal terms and at most 137 bits. -/
def Budget (d : Design) :=
  740000 * (d.numerator + 2 * d.coeff * (137 * D)) + 6 * (2 * unit) ≤
    740000 * (2 * unit)

theorem small_budget : Budget small := by unfold Budget; decide
theorem high_budget : Budget high := by unfold Budget; decide

private theorem combine {x y n a b : Nat} (hpos : 0 < a) (hx : a*x ≤ b*n)
    (hy : 740000*y ≤ 6*n) (hb : 740000*b + 6*a ≤ 740000*a) :
    x + y ≤ n := by
  apply Nat.le_of_mul_le_mul_left (c := 740000*a) _ (Nat.mul_pos (by decide) hpos)
  calc
    _ = 740000 * (a*x) + a * (740000*y) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm 740000 a y]
    _ ≤ 740000 * (b*n) + a * (6*n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
    _ = (740000*b + 6*a) * n := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a 6 n]
    _ ≤ _ := Nat.mul_le_mul_right _ hb

private theorem branch {ps : List Nat} {n : Nat} {d : Design} {w : Weights}
    (h : Input ps n) (c : Certificate d (low ps) n w) (hb : Budget d)
    (hcap : (tail ps).prod ≤ 10^41) : total ps (fun p => n/p) ≤ n := by
  obtain ⟨ht,hl⟩ := tail_bounds n hcap
  have hnd : (low ps).Nodup := List.Pairwise.filter _ h.distinct
  have hnorm : Normal (low ps) := fun p hp q hq =>
    h.normal p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1
  have hs := weighted hnd hnorm c (full_log h c hl)
  have hc := scaled_recip n (xs := low ps)
    (fun p hp => h.positive p (List.mem_filter.mp hp).1)
  rw [split_sum]
  apply combine (a := 2*unit) (by decide) _ ht hb
  rw [Nat.mul_assoc]
  have hw := Nat.mul_le_mul_left 2 hc
  rw [← Nat.mul_assoc 2 _ n] at hw
  exact Nat.le_trans hw (Nat.mul_le_mul_right _ hs)

/-- Conditional product theorem. The hypotheses name the remaining
graph, CRT and polynomial certificate obligations via Input and Certificate. -/
theorem product {ps : List Nat} {n : Nat}
    (hrec : n < (ps.map (fun p => n / p)).sum) (h : Input ps n) :
    10^41 < (ps.filter (fun p => 740000 < p)).prod := by
  apply Nat.lt_of_not_ge
  intro hcap
  apply Nat.not_le_of_lt hrec
  rcases Nat.le_total n (10^65319) with hsmall | hhigh
  · obtain ⟨w, hw⟩ := h.small_case hsmall
    exact branch h hw small_budget hcap
  · obtain ⟨w, hw⟩ := h.high_case hhigh
    exact branch h hw high_budget hcap

end Giuga.Product
#print axioms Giuga.Product.product
