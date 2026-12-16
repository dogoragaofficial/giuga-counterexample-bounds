import Std

/-!
The degree-ten polynomial inequalities in §3 of the large-prime argument.
Coefficients are listed in increasing degree. The checks use integer powers
and modular arithmetic only. The estimates are uniform in the degree, the
two coefficient lists, the rule tables and the scale of the logarithms.
-/
namespace Giuga.Polynomial

def eval : List Int → Int → Int
  | [], _ => 0
  | a :: as, x => a + x * eval as x

def addConstant (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => (a + b) :: bs

private theorem eval_addConstant (a : Int) (bs : List Int) (x : Int) :
    eval (addConstant a bs) x = a + eval bs x := by
  cases bs <;> simp [eval, addConstant, Int.add_assoc]

/-- Coefficients of `F(a + Z)` by polynomial Horner substitution. -/
def shift (a : Int) : List Int → List Int
  | [] => []
  | b :: bs =>
    let t := shift a bs
    addConstant b (mulLinear a t)
where
  mulLinear (a : Int) : List Int → List Int
    | [] => []
    | b :: bs => (a * b) :: addConstant b (mulLinear a bs)

private theorem eval_mulLinear (a : Int) (cs : List Int) (z : Int) :
    eval (shift.mulLinear a cs) z = (a + z) * eval cs z := by
  induction cs with
  | nil => simp [eval, shift.mulLinear]
  | cons c cs ih =>
    rw [shift.mulLinear, eval, eval_addConstant, ih, eval]
    grind only

theorem eval_shift (a : Int) (cs : List Int) (z : Int) :
    eval (shift a cs) z = eval cs (a + z) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [shift, eval_addConstant, eval_mulLinear, ih, eval]

/-- On the shifted list `F(a+Z)`, coefficient j must be divisible by
`step ^ (k-j)`. Tests beyond j = k-1 are automatic. -/
def taylor (step : Nat) : Nat → List Int → Prop
  | _, [] => True
  | k, b :: bs => ((step : Int) ^ k ∣ b) ∧ taylor step (k - 1) bs

theorem taylor_dvd {bs : List Int} {step k : Nat} {z : Int}
    (ht : taylor step k bs) (hz : (step : Int) ∣ z) :
    (step : Int) ^ k ∣ eval bs z := by
  induction bs generalizing k with
  | nil => exact Int.dvd_zero _
  | cons b bs ih =>
    rw [taylor] at ht
    cases k with
    | zero => simp
    | succ k =>
      rw [eval]
      apply Int.dvd_add ht.1
      rw [Int.pow_succ, Int.mul_comm z]
      exact Int.mul_dvd_mul (ih ht.2) hz

theorem lift {cs : List Int} {r a s k n : Nat}
    (ht : taylor (r^s) k (shift a cs))
    (hr : n % (r^s) = a % (r^s)) :
    r^(s*k) ∣ (eval cs n).natAbs := by
  have hz : ((r^s : Nat) : Int) ∣ (n : Int) - (a : Int) := by
    apply Int.dvd_of_emod_eq_zero
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [← Int.natCast_emod, ← Int.natCast_emod, hr]
  have h := taylor_dvd ht hz
  rw [eval_shift, Int.add_comm, Int.sub_add_cancel, ← Int.natCast_pow] at h
  rw [Nat.pow_mul]
  exact Int.natAbs_dvd_natAbs.mpr h

private theorem eval_emod (cs : List Int) (x m : Int) :
    eval cs x % m = eval cs (x % m) % m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [eval, eval, Int.add_emod, Int.add_emod _ ((x % m) * _), Int.mul_emod,
      Int.mul_emod (x % m) (eval cs (x % m)), ih, Int.emod_emod]

/-- A modulus with no root rules out zero at every nonnegative integer. -/
theorem noRoot {cs : List Int} {m : Nat} (hm : 0 < m)
    (ht : ∀ i : Nat, i < m → eval cs i % (m : Int) ≠ 0) (n : Nat) :
    eval cs n ≠ 0 := by
  intro h
  apply ht (n % m) (Nat.mod_lt n hm)
  rw [Int.natCast_emod, ← eval_emod, h, Int.zero_emod]

/-- Height envelope before taking its bit length. -/
def mass : List Int → Nat → Nat
  | [], _ => 0
  | a :: as, x => a.natAbs + x * mass as x

theorem eval_le (cs : List Int) (n : Nat) :
    (eval cs n).natAbs ≤ mass cs n := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [eval, mass]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left n ih)

theorem mass_mono (cs : List Int) {n X : Nat} (h : n ≤ X) :
    mass cs n ≤ mass cs X := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul h ih)

/-- For n ≥ X, normalizing the mass by the degree gives a nonincreasing bound. -/
theorem mass_scaled {cs : List Int} {n X d : Nat} (h : X ≤ n) (hl : cs.length ≤ d + 1) :
    mass cs n * X^d ≤ mass cs X * n^d := by
  induction cs generalizing d with
  | nil => simp [mass]
  | cons c cs ih =>
    rw [List.length_cons] at hl
    cases d with
    | zero =>
      have rem : cs = [] := List.length_eq_zero_iff.mp (by omega)
      simp [rem, mass]
    | succ d =>
      rw [mass, mass, Nat.add_mul, Nat.add_mul]
      apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        _ = n * X * (mass cs n * X^d) := by ac_rfl
        _ ≤ n * X * (mass cs X * n^d) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ac_rfl

/-- Both branches of (6), with d = 0 on the small side and the degree
bound on the large side. The subtraction is in natural numbers, so even
a very weak supplied height cannot make the bound smaller. -/
theorem height {cs : List Int} {n X h H d : Nat}
    (hX : 2^h ≤ X) (hH : mass cs X < 2 ^ H)
    (branch : (n ≤ X ∧ d = 0) ∨ (X ≤ n ∧ cs.length ≤ d+1)) :
    (eval cs n).natAbs ≤ 2 ^ (H - d*h) * n^d := by
  apply Nat.le_trans (eval_le _ _)
  rcases branch with ⟨hb,rfl⟩ | ⟨hb, hl⟩
  · simpa using Nat.le_trans (mass_mono cs hb) (Nat.le_of_lt hH)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := d*h))
    calc
      _ = mass cs n * (2^h)^d := by rw [Nat.mul_comm d h, Nat.pow_mul]
      _ ≤ mass cs n * X^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
      _ ≤ mass cs X * n^d := mass_scaled hb hl
      _ ≤ 2 ^ (H - d*h + d*h) * n^d := Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.le_of_lt hH) (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = _ := by rw [Nat.pow_add]; ac_rfl

/-- Each row uses one base r and lower bound L/D for its binary logarithm.
Setting b or t to zero disables the corresponding test. -/
structure Rule where
  r : Nat
  b : Nat
  q : Nat
  e : Nat
  t : Nat
  L : Nat

def Rule.test (w : Rule) (cs : List Int) (D : Nat) : Prop :=
  2 ^ w.L ≤ w.r ^ D ∧
  (0 < w.b → taylor (w.r^2) w.b (shift w.r cs)) ∧
  (0 < w.t → w.r < w.q ∧ 0 < w.e ∧ w.r ^ w.e ∣ w.q - 1 ∧
    taylor (w.r ^ w.e) w.t (shift 1 cs))

def Rule.exponent (w : Rule) (xs : List Nat) : Nat :=
  (if w.r ∈ xs then 2*w.b else 0) + (if w.q ∈ xs then w.e*w.t else 0)

def Rule.credit (w : Rule) (p : Nat) : Nat :=
  (if p = w.r then (2*w.b)*w.L else 0) + (if p = w.q then (w.e*w.t)*w.L else 0)

def Rule.power (w : Rule) (xs : List Nat) : Nat := w.r ^ w.exponent xs

structure Local (xs : List Nat) (n : Nat) : Prop where
  distinct : xs.Nodup
  normal : ∀ p ∈ xs, ∀ q ∈ xs, p < q → (q-1) % p ≠ 0
  square : ∀ p ∈ xs, n % (p^2) = p % (p^2)
  pred : ∀ p ∈ xs, n % (p - 1) = 1 % (p - 1)

/-- Normality prevents simultaneous positive credits from the same row. -/
theorem Rule.power_dvd {w : Rule} {xs : List Nat} {n D : Nat} {cs : List Int}
    (h : Local xs n) (hw : w.test cs D) :
    w.power xs ∣ (eval cs n).natAbs := by
  unfold Rule.power Rule.exponent
  by_cases ht : 0 < w.t ∧ w.q ∈ xs
  · obtain ⟨hl,he,hdiv,htay⟩ := hw.2.2 ht.1
    have hr : w.r ∉ xs := by
      intro hr
      have hrq : w.r ∣ w.q - 1 := Nat.dvd_trans
        (by simpa using Nat.pow_dvd_pow w.r (show 1 ≤ w.e from he)) hdiv
      exact h.normal _ hr _ ht.2 hl (Nat.mod_eq_zero_of_dvd hrq)
    have hmod : n % (w.r ^ w.e) = 1 % (w.r ^ w.e) := by
      rw [← Nat.mod_mod_of_dvd n hdiv, ← Nat.mod_mod_of_dvd 1 hdiv, h.pred _ ht.2]
    rw [ite_eq_right hr, ite_eq_left ht.2, Nat.zero_add]
    exact lift (a := 1) htay hmod
  · have hz : (if w.q ∈ xs then w.e * w.t else 0) = 0 := by
      split
      · rename_i hq
        have ht0 : w.t = 0 := by
          have : ¬ 0 < w.t := fun e => ht ⟨e,hq⟩
          omega
        simp [ht0]
      · rfl
    rw [hz, Nat.add_zero]
    split
    · rename_i hr
      cases Nat.eq_zero_or_pos w.b with
      | inl hb => simp [hb]
      | inr hb => exact lift (hw.2.1 hb) (h.square _ hr)
    · simp

private theorem coprimeProd {C : List Nat} {p : Nat}
    (h : ∀ q ∈ C, Nat.Coprime p q) : Nat.Coprime p C.prod := by
  induction C with
  | nil => exact Nat.coprime_one_right p
  | cons q C ih =>
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

def aggregate (ws : List Rule) (xs : List Nat) := (ws.map (fun w => w.power xs)).prod

/-- Distinct coprime bases allow multiplying all certified divisibilities. -/
theorem aggregate_dvd {ws : List Rule} {xs : List Nat} {n D : Nat} {cs : List Int}
    (h : Local xs n) (ht : ∀ w ∈ ws, w.test cs D)
    (hc : ws.Pairwise (fun a b => Nat.Coprime a.r b.r)) :
    aggregate ws xs ∣ (eval cs n).natAbs := by
  induction ws with
  | nil => exact Nat.one_dvd _
  | cons w ws ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hc
    have hcp : Nat.Coprime (w.power xs) (aggregate ws xs) := by
      apply coprimeProd
      intro q hq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      exact (hhead v hv).pow _ _
    exact hcp.mul_dvd_of_dvd_of_dvd (Rule.power_dvd h (ht w (by simp)))
      (ih (fun v hv => ht v (List.mem_cons_of_mem _ hv)) htail)

def credit (ws : List Rule) (p : Nat) := (ws.map (fun w => w.credit p)).sum

private theorem sumAdd (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun p => f p + g p)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem trigger (p k : Nat) {xs : List Nat} (h : xs.Nodup) :
    (xs.map (fun x => if x = p then k else 0)).sum = if p ∈ xs then k else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ih hs]
    by_cases he : x = p
    · subst x
      simp [hn]
    · simp [he, Ne.symm he]

theorem Rule.credit_total (w : Rule) {xs : List Nat} (h : xs.Nodup) :
    (xs.map w.credit).sum = w.exponent xs * w.L := by
  unfold Rule.credit Rule.exponent
  rw [sumAdd, trigger _ _ h, trigger _ _ h, Nat.add_mul]
  split <;> split <;> simp only [Nat.zero_mul] <;> rfl

theorem credit_bound {ws : List Rule} {xs : List Nat} {D : Nat} {cs : List Int}
    (h : xs.Nodup) (ht : ∀ w ∈ ws, w.test cs D) :
    2 ^ (xs.map (credit ws)).sum ≤ (aggregate ws xs) ^ D := by
  induction ws with
  | nil =>
    have hz : (xs.map (credit [])).sum = 0 := by
      clear h
      induction xs <;> simp_all [credit]
    rw [hz]
    simp [aggregate]
  | cons w ws ih =>
    have hw := (ht w (by simp)).1
    have hr : credit (w :: ws) = fun p => w.credit p + credit ws p := by
      funext p
      simp [credit]
    have ha : aggregate (w :: ws) xs = w.power xs * aggregate ws xs := by
      simp [aggregate]
    rw [hr, sumAdd, Nat.pow_add, ha, Nat.mul_pow, Rule.credit_total _ h]
    apply Nat.mul_le_mul _ (ih (fun v hv => ht v (List.mem_cons_of_mem _ hv)))
    rw [Rule.power, Nat.mul_comm, Nat.pow_mul, ← Nat.pow_mul w.r, Nat.mul_comm _ D, Nat.pow_mul w.r]
    exact Nat.pow_le_pow_left hw _

/-- Integer formulation of the polynomial credit bound (6) at scale D.
The same statement applies to both coefficient lists and to either size regime. -/
theorem polynomial {ws : List Rule} {xs : List Nat} {n D m X h H d : Nat} {cs : List Int}
    (loc : Local xs n) (ht : ∀ w ∈ ws, w.test cs D)
    (hc : ws.Pairwise (fun a b => Nat.Coprime a.r b.r))
    (hm : 0 < m) (hr : ∀ i : Nat, i < m → eval cs i % (m : Int) ≠ 0)
    (hX : 2^h ≤ X) (hH : mass cs X < 2 ^ H)
    (branch : (n ≤ X ∧ d = 0) ∨ (X ≤ n ∧ cs.length ≤ d+1)) :
    2 ^ (xs.map (credit ws)).sum ≤ 2 ^ ((H - d*h) * D) * (n^D)^d := by
  have hp := Int.natAbs_pos.mpr (noRoot hm hr n)
  have hdiv := Nat.le_of_dvd hp (aggregate_dvd loc ht hc)
  have hagg := Nat.le_trans hdiv (height hX hH branch)
  apply Nat.le_trans (credit_bound loc.distinct ht)
  apply Nat.le_trans (Nat.pow_le_pow_left hagg D)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul n d D, Nat.mul_comm d D, Nat.pow_mul n]
  exact Nat.le_refl _

end Giuga.Polynomial
