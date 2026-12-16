import Count
import Local

/-!
A direct bound on the reference product.  At each stage P consists of
the common factors and the additions already taken.  Its error is computed
from P itself.  The unprocessed factors can be in any order.
-/
namespace Giuga.Second

def Positive (xs : List Nat) : Prop := ∀ p ∈ xs, 0 < p

theorem Positive.prod {xs : List Nat} (h : Positive xs) : 0 < xs.prod := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h p List.mem_cons_self)
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem Positive.join {xs ys : List Nat} (hx : Positive xs) (hy : Positive ys) :
    Positive (xs ++ ys) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hx p) (hy p)

def total (P : List Nat) : Nat := Count.cofactorSum P.prod P

private theorem scale {L : List Nat} {b : Nat} (hd : ∀ p ∈ L, p ∣ b) (a : Nat) :
    Count.cofactorSum (a * b) L = a * Count.cofactorSum b L := by
  induction L with
  | nil => simp [Count.cofactorSum]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hd
    change a * b / p + Count.cofactorSum (a * b) ps =
      a * (b / p + Count.cofactorSum b ps)
    rw [Nat.mul_add, Nat.mul_div_assoc a hp, ih ht]

theorem total_join (L R : List Nat) :
    total (L ++ R) = total L * R.prod + L.prod * total R := by
  have join (a : Nat) : Count.cofactorSum a (L ++ R) =
      Count.cofactorSum a L + Count.cofactorSum a R := by
    simp only [Count.cofactorSum, List.map_append, List.sum_append]
  unfold total
  rw [List.prod_append, join, scale (fun _ hp => Local.divides_product hp) L.prod,
    Nat.mul_comm L.prod R.prod, scale (fun _ hp => Local.divides_product hp) R.prod,
    Nat.mul_comm R.prod]

theorem perm_prod {L R : List Nat} (h : L.Perm R) : L.prod = R.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons, ih]
  | swap _ _ _ => simp only [List.prod_cons, Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem perm_total {L R : List Nat} (h : L.Perm R) : total L = total R := by
  have hs {xs ys : List Nat} (hxy : xs.Perm ys) : xs.sum = ys.sum := by
    induction hxy with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons, ih]
    | swap _ _ _ => simp only [List.sum_cons, Nat.add_left_comm]
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  unfold total Count.cofactorSum
  rw [perm_prod h]
  exact hs (h.map _)

/-- We need one least element at a time, with no global sort. -/
private theorem pick {T : List Nat} (hne : T ≠ []) :
    ∃ q U, T.Perm (q :: U) ∧ ∀ p ∈ T, q ≤ p := by
  induction T with
  | nil => exact (hne rfl).elim
  | cons p ps ih =>
    by_cases h : ps = []
    · subst ps
      exact ⟨p, [], .refl _, by simp⟩
    obtain ⟨q, U, hp, hm⟩ := ih h
    rcases Nat.le_total p q with hpq | hqp
    · exact ⟨p, ps, .refl _, List.forall_mem_cons.mpr
        ⟨Nat.le_refl _, fun x hx => Nat.le_trans hpq (hm x hx)⟩⟩
    · exact ⟨q, p :: U, (hp.cons p).trans (.swap _ _ _),
        List.forall_mem_cons.mpr ⟨hqp, hm⟩⟩

/-- Cleared distance from the reciprocal sum of P to one. -/
def gap (P : List Nat) : Nat := ((P.prod : Int) - (total P : Int)).natAbs

def Spacing (g d : Nat) : Prop :=
  ∀ (z : Nat) (j : Int), 0 < z → z < g →
    g < 10 ^ 7 * z * (j * (g : Int) - (z : Int) * (d : Int)).natAbs

/-- The approximation error at a prefix is exactly the squared missing
product times that prefix's gap.  No variable numerator is carried from
one step to the next. -/
private theorem prefix_estimate {C M A : List Nat} {g d : Nat}
    (hg : (C ++ M).prod = g) (hd : total (C ++ M) = g + d)
    (ha : Spacing g d) (hz : 0 < M.prod * A.prod) (hzg : M.prod * A.prod < g) :
    g < 10 ^ 7 * (M.prod * A.prod) * (M.prod ^ 2 * gap (C ++ A)) := by
  let j : Int := (total M : Int) * A.prod - (M.prod : Int) * total A
  have e : j * (g : Int) - ↑(M.prod * A.prod) * (d : Int) =
      (↑(M.prod ^ 2) : Int) * (↑(C ++ A).prod - ↑(total (C ++ A))) := by
    rw [List.prod_append] at hg
    rw [total_join] at hd
    subst g
    have hh := congrArg (fun x : Nat => (x : Int)) hd
    simp only [Int.natCast_add, Int.natCast_mul] at hh
    have hdelta : (d : Int) =
        (total C : Int) * M.prod + (C.prod : Int) * total M - (C.prod : Int) * M.prod := by
      omega
    unfold j
    rw [List.prod_append, total_join, hdelta]
    simp only [Int.natCast_add, Int.natCast_mul, Nat.pow_two]
    grind only
  have hb := ha _ j hz hzg
  rw [e, Int.natAbs_mul, Int.natAbs_natCast] at hb
  exact hb

private theorem floor_sum {T : List Nat} {q : Nat} (hm : ∀ p ∈ T, q ≤ p) :
    q * total T ≤ T.length * T.prod := by
  have bound (L : List Nat) (hL : ∀ p ∈ L, q ≤ p ∧ p ∣ T.prod) :
      q * Count.cofactorSum T.prod L ≤ L.length * T.prod := by
    induction L with
    | nil => simp [Count.cofactorSum]
    | cons p ps ih =>
      obtain ⟨⟨hle, hdiv⟩, ht⟩ := List.forall_mem_cons.mp hL
      have hh := Nat.mul_le_mul_right (T.prod / p) hle
      rw [Nat.mul_comm p, Nat.div_mul_cancel hdiv] at hh
      change q * (T.prod / p + Count.cofactorSum T.prod ps) ≤ (ps.length + 1) * T.prod
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm _ T.prod]
      exact Nat.add_le_add hh (ih ht)
  exact bound T fun p hp => ⟨hm p hp, Local.divides_product hp⟩

/-- Before completion the prefix lies on the low side of one. -/
private theorem gap_bound {P T : List Nat} {q : Nat}
    (hp : Positive P) (ht : Positive T) (hne : T ≠ [])
    (hm : ∀ p ∈ T, q ≤ p) (hlen : T.length ≤ 3)
    (he : total (P ++ T) = (P ++ T).prod + 1) :
    gap P * q ≤ 3 * P.prod := by
  have hpos : 0 < total T := by
    cases T with
    | nil => exact (hne rfl).elim
    | cons r rs =>
      have hr := ht r List.mem_cons_self
      have hd : r ∣ (r :: rs).prod := Local.divides_product List.mem_cons_self
      exact Nat.lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd ht.prod hd) hr) (Nat.le_add_right _ _)
  rw [total_join, List.prod_append] at he
  have hle : total P ≤ P.prod := by
    have := Nat.mul_pos hp.prod hpos
    exact Nat.le_of_mul_le_mul_right (by omega) ht.prod
  have hd : gap P + total P = P.prod := by unfold gap; omega
  have hu : gap P * T.prod ≤ P.prod * total T := by
    have := congrArg (fun x => x * T.prod) hd
    rw [Nat.add_mul] at this
    omega
  have hs := Nat.le_trans (floor_sum hm) (Nat.mul_le_mul_right T.prod hlen)
  apply Nat.le_of_mul_le_mul_right _ ht.prod
  calc
    _ = gap P * T.prod * q := by grind only
    _ ≤ P.prod * total T * q := Nat.mul_le_mul_right _ hu
    _ = P.prod * (q * total T) := by grind only
    _ ≤ P.prod * (3 * T.prod) := Nat.mul_le_mul_left _ hs
    _ = _ := by grind only

private theorem step_bound {g z m b e q : Nat}
    (hq : 0 < q) (hb : m ^ 2 * b = z * g)
    (hgap : e * q ≤ 3 * b) (hsep : g < 10 ^ 7 * z * (m ^ 2 * e)) :
    10 ^ 4 * (z * q) ≤ (10 ^ 4 * z) ^ 3 := by
  have hq' : q < 10 ^ 8 * z ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := g)
    calc
      _ < q * (10 ^ 7 * z * (m ^ 2 * e)) := Nat.mul_lt_mul_of_pos_left hsep hq
      _ = (10 ^ 7 * z * m ^ 2) * (e * q) := by grind only
      _ ≤ (10 ^ 7 * z * m ^ 2) * (3 * b) := Nat.mul_le_mul_left _ hgap
      _ = 30000000 * z * (m ^ 2 * b) := by grind only
      _ = 30000000 * (z ^ 2 * g) := by rw [hb]; grind only
      _ ≤ 10 ^ 8 * (z ^ 2 * g) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [Nat.mul_assoc]
  calc
    _ ≤ 10 ^ 4 * (z * (10 ^ 8 * z ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hq'))
    _ = _ := by grind only

/-- A closed bound, valid also if the initial denominator, or any intermediate
one, reaches g.  The factor 10^4 absorbs the constant in the cubic step. -/
theorem envelope {C M A T : List Nat} {g d k : Nat}
    (hc : Positive C) (hm : Positive M)
    (hg : (C ++ M).prod = g) (hd : total (C ++ M) = g + d)
    (ha : Spacing g d) (hu : Positive A) (ht : Positive T)
    (he : total ((C ++ A) ++ T) = ((C ++ A) ++ T).prod + 1)
    (hk : T.length = k) (hle : k ≤ 3) :
    g ≤ 10 ^ 7 * M.prod ^ 2 * (10 ^ 4 * (M.prod * A.prod)) ^ (3 ^ k) := by
  induction k using Nat.strongRecOn generalizing A T with
  | ind k ih =>
    have hz := Nat.mul_pos hm.prod hu.prod
    by_cases hzg : M.prod * A.prod < g
    · have hsep := prefix_estimate hg hd ha hz hzg
      by_cases hnil : T = []
      · subst T
        rw [List.append_nil] at he
        have hgap : gap (C ++ A) = 1 := by unfold gap; omega
        rw [hgap, Nat.mul_one] at hsep
        simp only [List.length_nil] at hk
        rw [← hk, Nat.pow_zero, Nat.pow_one]
        calc
          _ ≤ 10 ^ 7 * (M.prod * A.prod) * M.prod ^ 2 := Nat.le_of_lt hsep
          _ = 10 ^ 7 * M.prod ^ 2 * (M.prod * A.prod) := by grind only
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
      obtain ⟨q, U, hperm, hmin⟩ := pick hnil
      have hqu : Positive (q :: U) := fun p hp => ht p (hperm.mem_iff.mpr hp)
      have hq := hqu q List.mem_cons_self
      have hnext : 10 ^ 4 * (M.prod * (A ++ [q]).prod) ≤
          (10 ^ 4 * (M.prod * A.prod)) ^ 3 := by
        rw [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one, ← Nat.mul_assoc M.prod]
        apply step_bound hq _ (gap_bound (hc.join hu) ht hnil hmin (by omega) he) hsep
        rw [← hg, List.prod_append, List.prod_append]
        grind only
      have hk' : U.length + 1 = k := hperm.length_eq.symm.trans hk
      have hrem : Positive U := fun p hp => hqu p (List.mem_cons_of_mem _ hp)
      have hnew : Positive (A ++ [q]) := hu.join (by simpa [Positive] using hq)
      have hfin : total ((C ++ (A ++ [q])) ++ U) = ((C ++ (A ++ [q])) ++ U).prod + 1 := by
        have hw := List.Perm.append_left (C ++ A) hperm
        rw [perm_total hw, perm_prod hw] at he
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using he
      have hrec := ih U.length (by omega) hnew hrem hfin rfl (by omega)
      apply Nat.le_trans hrec
      rw [← hk', Nat.pow_succ 3 U.length, Nat.mul_comm (3 ^ U.length) 3, Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnext _)
    · have hbase := Nat.mul_pos (by decide : 0 < 10 ^ 4) hz
      have hexp : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)
      have hpow := Nat.pow_le_pow_right hbase hexp
      rw [Nat.pow_one] at hpow
      exact Nat.le_trans (Nat.le_of_not_gt hzg)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10 ^ 4))
          (Nat.le_trans hpow (Nat.le_mul_of_pos_left _
            (Nat.mul_pos (by decide) (Nat.pow_pos hm.prod)))))

end Giuga.Second
