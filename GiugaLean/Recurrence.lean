import Std

/-!
# Excluding short tails in the 8,138-factor case

The arithmetic here is integral. For a list of positive integers, `num xs`
is the sum of products with one entry deleted, so that `num xs / xs.prod`
in rational arithmetic is the sum of the reciprocals.

The initial data use a common list and the three lists of changes to it.
The proof starts with the reciprocal identity for the *whole* candidate.
It derives the change-of-set identity, the estimate for each additional factor,
and the final contradiction. The theorem is conditional on the supplied data,
the size of the reference product, the approximation estimate (5), and the
two bounds on the counts t and s.
-/

namespace Giuga.Recurrence

def num : List Nat → Nat
  | [] => 0
  | p :: ps => ps.prod + p * num ps

theorem num_append (xs ys : List Nat) :
    num (xs ++ ys) = num xs * ys.prod + xs.prod * num ys := by
  induction xs with
  | nil => simp [num]
  | cons p ps ih =>
    simp only [List.cons_append, num, List.prod_append, List.prod_cons, ih]
    grind only

/-- Lists in the decomposition G = common ∪ missing, S = common ∪ small ∪ tail.
The algebra does not need primality, distinctness or a lower cutoff on the tail. -/
structure Input (s t g delta : Nat) where
  common : List Nat
  missing : List Nat
  small : List Nat
  tail : List Nat
  missingLen : missing.length = s
  smallLen : small.length + t = s + 3
  tailLen : tail.length = t
  missingBounds : ∀ p ∈ missing, 0 < p ∧ p ≤ 321053
  smallBounds : ∀ p ∈ small, 0 < p ∧ p ≤ 10 ^ 8
  tailPos : ∀ p ∈ tail, 0 < p
  sorted : tail.Pairwise (· ≤ ·)
  reference : g = (common ++ missing).prod
  surplus : num (common ++ missing) = g + delta
  reciprocal : num (common ++ (small ++ tail)) =
    (common ++ (small ++ tail)).prod + 1

/-- The integer version of (5). -/
def Approx (g delta : Nat) : Prop :=
  ∀ (z : Nat) (j : Int), 0 < z → z < g →
    g < 10 ^ 7 * z * (j * (g : Int) - (z : Int) * (delta : Int)).natAbs

/-- Equation (6) after clearing denominators. Here V is the omitted product,
z the current denominator, j the signed numerator of the change in reciprocal
sums and qs the list of factors yet to be processed. -/
def Fits (g delta V z : Nat) (j : Int) (qs : List Nat) : Prop :=
  (j * (g : Int) - (z : Int) * (delta : Int)) * (qs.prod : Int) + ↑(V ^ 2) =
    ↑(z * g * num qs)

private theorem change {c m a rc rm ra g d : Nat} (hg : g = c * m)
    (hd : rc * m + c * rm = g + d) (hs : rc * a + c * ra = c * a + 1) :
    g * a * rm + m ^ 2 = g * m * ra + m * a * d := by
  subst g
  have hh := congrArg (fun x => m ^ 2 * x) hs
  have hj := congrArg (fun x => m * a * x) hd
  grind only

theorem start {s t g delta : Nat} (h : Input s t g delta) :
    Fits g delta h.missing.prod (h.missing.prod * h.small.prod)
      (↑(num h.missing * h.small.prod) - ↑(h.missing.prod * num h.small)) h.tail := by
  have hg := h.reference
  have hd := h.surplus
  have hs := h.reciprocal
  rw [List.prod_append] at hg
  rw [num_append] at hd
  rw [num_append, List.prod_append (l₁ := h.common)] at hs
  have hc := change hg hd hs
  rw [List.prod_append, num_append] at hc
  have hi := congrArg (fun (x : Nat) => (x : Int)) hc
  unfold Fits
  simp only [Int.natCast_add, Int.natCast_mul] at hi ⊢
  grind only

theorem advance {g d V z q : Nat} {j : Int} {qs : List Nat}
    (h : Fits g d V z j (q :: qs)) :
    Fits g d V (z * q) (j * ↑q - ↑z) qs := by
  simp only [Fits, num, List.prod_cons, Int.natCast_add, Int.natCast_mul] at h ⊢
  grind only

private theorem product_pos {xs : List Nat} (h : ∀ p ∈ xs, 0 < p) :
    0 < xs.prod := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h p List.mem_cons_self)
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem product_le {xs : List Nat} {m : Nat} (h : ∀ p ∈ xs, p ≤ m) :
    xs.prod ≤ m ^ xs.length := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
      (h p List.mem_cons_self)

/-- For q no larger than any remaining factor, their reciprocal sum is at most
their number divided by q. -/
theorem sum_le {q : Nat} {xs : List Nat} (h : ∀ p ∈ xs, q ≤ p) :
    q * num xs ≤ xs.length * xs.prod := by
  induction xs with
  | nil => simp [num]
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hu := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [num, List.length_cons, List.prod_cons, Nat.mul_add]
    calc
      _ = q * ps.prod + p * (q * num ps) := by grind only
      _ ≤ p * ps.prod + p * (ps.length * ps.prod) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_left _ hu)
      _ = _ := by grind only

/-- A nonempty tail has at most three terms. Bound the cleared residual at its
head by multiplying through by the positive product of the full tail. -/
theorem residual {g d V z q : Nat} {j : Int} {qs : List Nat}
    (h : Fits g d V z j (q :: qs)) (hV : V ^ 2 ≤ z * g)
    (hp : ∀ p ∈ q :: qs, 0 < p) (hord : (q :: qs).Pairwise (· ≤ ·))
    (hsize : (q :: qs).length ≤ 3) :
    (j * (g : Int) - (z : Int) * (d : Int)).natAbs * q ≤ 3 * z * g := by
  let I := j * (g : Int) - (z : Int) * (d : Int)
  let xs := q :: qs
  have hxs : 0 < xs.prod := product_pos hp
  have hnum : 0 < num xs := by
    have htail := product_pos (xs := qs) (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    exact Nat.lt_of_lt_of_le htail (Nat.le_add_right qs.prod _)
  have hV' := Nat.le_trans hV (Nat.le_mul_of_pos_right (z * g) hnum)
  change I * (xs.prod : Int) + ↑(V ^ 2) = ↑(z * g * num xs) at h
  have hi : (I * (xs.prod : Int)).natAbs ≤ z * g * num xs := by omega
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hi
  have hmin : ∀ p ∈ xs, q ≤ p := by
    intro p hmem
    rcases List.mem_cons.mp hmem with heq | hm
    · exact Nat.le_of_eq heq.symm
    · exact (List.pairwise_cons.mp hord).1 p hm
  have hsum := Nat.le_trans (sum_le hmin) (Nat.mul_le_mul_right xs.prod hsize)
  apply Nat.le_of_mul_le_mul_right _ hxs
  change I.natAbs * q * xs.prod ≤ _
  calc
    _ = I.natAbs * xs.prod * q := by grind only
    _ ≤ z * g * num xs * q := Nat.mul_le_mul_right q hi
    _ = z * g * (q * num xs) := by grind only
    _ ≤ z * g * (3 * xs.prod) := Nat.mul_le_mul_left _ hsum
    _ = _ := by grind only

/-- One step of the cubic recurrence, obtained from the approximation bound and
the reciprocal identity. No bound on q is assumed. -/
theorem cubic {g d V z q : Nat} {j : Int} {qs : List Nat}
    (h : Fits g d V z j (q :: qs)) (ha : Approx g d)
    (hz : 0 < z) (hzg : z < g) (hV : V ^ 2 ≤ z * g)
    (hp : ∀ p ∈ q :: qs, 0 < p) (hord : (q :: qs).Pairwise (· ≤ ·))
    (hsize : (q :: qs).length ≤ 3) : z * q ≤ 10 ^ 8 * z ^ 3 := by
  let I := j * (g : Int) - (z : Int) * (d : Int)
  have hi : I.natAbs * q ≤ 3 * z * g := residual h hV hp hord hsize
  have hq : q < 10 ^ 8 * z ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := g)
    calc
      q * g < q * (10 ^ 7 * z * I.natAbs) :=
        Nat.mul_lt_mul_of_pos_left (ha z j hz hzg) (hp q List.mem_cons_self)
      _ = 10 ^ 7 * z * (I.natAbs * q) := by grind only
      _ ≤ 10 ^ 7 * z * (3 * z * g) := Nat.mul_le_mul_left _ hi
      _ = (3 * 10 ^ 7) * (z ^ 2 * g) := by grind only
      _ ≤ 10 ^ 8 * (z ^ 2 * g) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ 8 * z ^ 2 * g := by rw [Nat.mul_assoc]
  calc
    _ ≤ z * (10 ^ 8 * z ^ 2) := Nat.mul_le_mul_left _ (Nat.le_of_lt hq)
    _ = _ := by grind only

/-- At the final step the absolute residual is exactly V². -/
theorem terminal {g d V z : Nat} {j : Int} (h : Fits g d V z j [])
    (ha : Approx g d) (hz : 0 < z) (hzg : z < g) : g < 10 ^ 7 * z * V ^ 2 := by
  have he : (j * (g : Int) - (z : Int) * (d : Int)).natAbs = V ^ 2 := by
    simp only [Fits, num, List.prod_nil, Nat.mul_zero, Int.natCast_zero, Int.natCast_one, Int.mul_one] at h
    omega
  rw [← he]
  exact ha z j hz hzg

/-- Starting at exponent e, apply the update once per remaining prime. -/
def iter (e : Nat) : Nat → Nat
  | 0 => e
  | n + 1 => iter (3 * e + 8) n

theorem iter_ge (e n : Nat) : e ≤ iter e n := by
  induction n generalizing e with
  | zero => exact Nat.le_refl e
  | succ n ih =>
    rw [iter]
    exact Nat.le_trans (by omega) (ih (3 * e + 8))

/-- The final exponent bound suffices at *each* use of the approximation
estimate, since no intermediate exponent exceeds the final one. -/
theorem impossible {g d V z a e : Nat} {j : Int} {qs : List Nat}
    (hg : 10 ^ 40732 < g) (ha : Approx g d)
    (hv : V ≤ 10 ^ a) (hv0 : 0 < V)
    (h : Fits g d V z j qs) (hz : z ≤ 10 ^ e) (hvz : V ≤ z)
    (hp : ∀ p ∈ qs, 0 < p) (hord : qs.Pairwise (· ≤ ·)) (hsize : qs.length ≤ 3)
    (hfinal : 7 + 2 * a + iter e qs.length ≤ 40732) : False := by
  induction qs generalizing e z j with
  | nil =>
    simp only [List.length_nil, iter] at hfinal
    have hzg : z < g := Nat.lt_of_le_of_lt (Nat.le_trans hz
      (Nat.pow_le_pow_right (by decide) (by omega))) hg
    have hu := terminal h ha (Nat.lt_of_lt_of_le hv0 hvz) hzg
    have hl : 10 ^ 7 * z * V ^ 2 ≤ 10 ^ 40732 := by
      calc
        _ ≤ 10 ^ 7 * 10 ^ e * (10 ^ a) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) (Nat.pow_le_pow_left hv 2)
        _ = 10 ^ (7 + e + a * 2) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.not_lt_of_ge hl (Nat.lt_trans hg hu)
  | cons q qs ih =>
    have he := iter_ge e (q :: qs).length
    have hzg : z < g := Nat.lt_of_le_of_lt (Nat.le_trans hz
      (Nat.pow_le_pow_right (by decide) (by omega))) hg
    have hV : V ^ 2 ≤ z * g := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul hvz (Nat.le_trans hvz (Nat.le_of_lt hzg))
    have hc := cubic h ha (Nat.lt_of_lt_of_le hv0 hvz) hzg hV hp hord hsize
    have hz' : z * q ≤ 10 ^ (3 * e + 8) := by
      calc
        _ ≤ 10 ^ 8 * z ^ 3 := hc
        _ ≤ 10 ^ 8 * (10 ^ e) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 3)
        _ = 10 ^ (8 + e * 3) := by rw [← Nat.pow_mul, ← Nat.pow_add]
        _ = _ := by rw [Nat.add_comm 8, Nat.mul_comm e]
    apply ih (advance h) hz'
    · exact Nat.le_trans hvz (Nat.le_mul_of_pos_right _ (hp q List.mem_cons_self))
    · exact fun p hm => hp p (List.mem_cons_of_mem _ hm)
    · exact (List.pairwise_cons.mp hord).2
    · rw [List.length_cons] at hsize
      omega
    · exact hfinal

/-- The first excluded number of omissions in each case. -/
def cap (t : Nat) : Nat :=
  if t = 0 then 225 else if t = 1 then 190 else if t = 2 then 150 else 70

def finalExponent (t : Nat) : Nat :=
  7 + 2 * (6 * cap t) + iter (14 * cap t + 24) t

theorem four_exponents :
    [finalExponent 0, finalExponent 1, finalExponent 2, finalExponent 3] =
    [5881, 10347, 20955, 28059] := by decide

theorem exponents_ok {t : Nat} (h : t ≤ 3) : finalExponent t ≤ 40732 := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht with rfl | rfl | rfl | rfl <;> decide

/-- All four cases contradict the size of the reference product. -/
theorem exclude {s t g delta : Nat} (h : Input s t g delta) (hg : 10 ^ 40732 < g)
    (ha : Approx g delta) (ht : t ≤ 3) (hs : s < cap t) : False := by
  have vm : 0 < h.missing.prod := product_pos fun p hm => (h.missingBounds p hm).1
  have us : 0 < h.small.prod := product_pos fun p hm => (h.smallBounds p hm).1
  have hv : h.missing.prod ≤ 10 ^ (6 * cap t) := by
    calc
      _ ≤ (10 ^ 6) ^ h.missing.length := product_le
        fun p hm => Nat.le_trans (h.missingBounds p hm).2 (by decide)
      _ ≤ (10 ^ 6) ^ cap t :=
        Nat.pow_le_pow_right (by decide) (by rw [h.missingLen]; omega)
      _ = _ := (Nat.pow_mul _ _ _).symm
  have hsmall : h.small.prod ≤ 10 ^ (8 * h.small.length) := by
    rw [Nat.pow_mul]
    exact product_le fun p hm => (h.smallBounds p hm).2
  have hz : h.missing.prod * h.small.prod ≤ 10 ^ (14 * cap t + 24) := by
    calc
      _ ≤ 10 ^ (6 * cap t) * 10 ^ (8 * h.small.length) := Nat.mul_le_mul hv hsmall
      _ = 10 ^ (6 * cap t + 8 * h.small.length) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := h.smallLen; omega)
  apply impossible hg ha hv vm (start h) hz (Nat.le_mul_of_pos_right _ us)
    h.tailPos h.sorted
  · rw [h.tailLen]
    exact ht
  · rw [h.tailLen]
    exact exponents_ok ht

end Giuga.Recurrence
