import AppendixAEnlargedCover

/-!
The weight calculation of Count.lean with a variable cutoff. The same
groups serve both cutoffs because vertices above the cutoff have zero
weight. Only the original sources are charged for omissions. We bound
the contribution of the isolated new sources by their entire capacity.
-/
namespace Giuga.AppendixA.Enlarged
open Giuga.Count

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def w (B p : Nat) :=
  if B < p then 0 else (1000000000000 * B + p - 1) / p - 1000000000000

def reprice (B : Nat) (g : Group) : Row :=
  ⟨g.1.p, w B g.1.p, (leaves g).map (fun q => (q, w B q))⟩

def rows (B : Nat) := groups.map (reprice B)

def cap (B : Nat) := capacitySum (rows B) + (extra.map (w B)).sum

theorem missing_eq (B : Nat) (S : List Nat) :
    missing S (rows B) = (Reference.primes.filter (fun p => decide (p ∉ S))).length := by
  have same (gs : List Group) :
      missing S (gs.map (reprice B)) = missing S (gs.map Prod.fst) := by
    simp only [missing, List.filter_map, List.length_map, Function.comp_def, reprice]
    rfl
  rw [← Critical.missing_eq, ← originals, rows, same]

variable {B n : Nat} {S : List Nat}

private theorem weight_one (hB : B ≤ 368000) {p : Nat} (hp : 0 < p) :
    1000000000000 * B + penalty p * p ≤ (1000000000000 + w B p) * p := by
  unfold penalty
  split
  · rw [Nat.add_mul]
    omega
  · rw [Nat.zero_mul, Nat.add_zero]
    by_cases h : B < p
    · rw [w, ite_eq_left h, Nat.add_zero]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt h)
    have hdiv := (Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_succ_self ((1000000000000 * B + p - 1) / p))
    rw [Nat.succ_mul ((1000000000000 * B + p - 1) / p) p] at hdiv
    have hc : 1000000000000 * B ≤ ((1000000000000 * B + p - 1) / p) * p := by omega
    apply Nat.le_trans hc
    apply Nat.mul_le_mul_right
    rw [w, ite_eq_right h]
    omega

private theorem scale_sum (hB : B ≤ 368000) (hd : ∀ p ∈ S, 0 < p ∧ p ∣ n) :
    1000000000000 * B * cofactorSum n S + 996000000000 * largeCount S * n ≤
      (1000000000000 * S.length + (S.map (w B)).sum) * n := by
  induction S with
  | nil => simp [largeCount, cofactorSum]
  | cons p ps ih =>
    obtain ⟨⟨hp, hpn⟩, hps⟩ := List.forall_mem_cons.mp hd
    have hs := ih hps
    have h1 := Nat.mul_le_mul_right (n / p) (weight_one hB hp)
    have he : p * (n / p) = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hpn]
    rw [Nat.add_mul, Nat.mul_assoc (penalty p), Nat.mul_assoc (1000000000000 + w B p), he] at h1
    have hlarge :
        996000000000 * largeCount (p :: ps) = penalty p + 996000000000 * largeCount ps := by
      by_cases h : 100000000 < p <;> simp [largeCount, penalty, h, Nat.mul_add, Nat.add_comm]
    have hsum : cofactorSum n (p :: ps) = n / p + cofactorSum n ps := by simp [cofactorSum]
    rw [hsum, hlarge, List.length_cons, List.map_cons, List.sum_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at h1 hs ⊢
    omega

private theorem strict (hb : 0 < B) (hB : B ≤ 368000) (h : Local.Factors n S) :
    1000000000000 * B + 996000000000 * largeCount S <
      1000000000000 * S.length + (S.map (w B)).sum := by
  have ht := Nat.mul_lt_mul_of_pos_left h.reciprocal
    (Nat.mul_pos (by decide : 0 < 1000000000000) hb)
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  rw [Nat.add_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht _) (scale_sum hB h.divisors)

private def charge (B : Nat) (S xs : List Nat) :=
  (xs.map (fun p => selected S p (w B p))).sum

private theorem charge_add {p : Nat} (hp : p ∉ S) (xs : List Nat) :
    charge B (p::S) xs = charge B [p] xs + charge B S xs := by
  induction xs with
  | nil => simp [charge]
  | cons q qs ih =>
    have he : selected (p::S) q (w B q) = selected [p] q (w B q) + selected S q (w B q) := by
      by_cases e : q = p
      · subst q; simp [selected, hp]
      · simp [selected, e]
    simp only [charge, List.map_cons, List.sum_cons] at ih ⊢
    rw [he, ih]
    omega

private theorem charge_lower {xs : List Nat} (hB : B ≤ 368000) (hd : S.Nodup)
    (hc : ∀ p ∈ S, p ≤ 368000 → p ∈ xs) :
    (S.map (w B)).sum ≤ charge B S xs := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    obtain ⟨hp, hr⟩ := List.forall_mem_cons.mp hc
    rw [List.map_cons, List.sum_cons, charge_add hn]
    apply Nat.add_le_add _ (ih ht hr)
    by_cases h : p ≤ 368000
    · have hmem := hp h
      clear hp hr ih hc
      induction xs with
      | nil => simp at hmem
      | cons q qs ih =>
        rw [charge, List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with he | hm
        · subst q; simp [selected]
        · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)
    · rw [w, ite_eq_left (show B < p by omega)]
      exact Nat.zero_le _

private theorem charge_le (B : Nat) (S xs : List Nat) :
    charge B S xs ≤ (xs.map (w B)).sum := by
  induction xs with
  | nil => simp [charge]
  | cons p ps ih =>
    rw [charge, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (by unfold selected; split <;> omega) ih

private theorem charge_zero {xs : List Nat} (hn : ∀ q ∈ xs, q ∉ S) : charge B S xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hn
    simp only [charge, List.map_cons, List.sum_cons, selected, ite_eq_right hp, Nat.zero_add]
    exact ih ht

private theorem row_bound {g : Group} (hn : normal S) (hv : Critical.ok (reprice B g) = true) :
    charge B S (vertices g) + (if g.1.p ∈ S then 0 else (reprice B g).slack) ≤
      (reprice B g).capacity := by
  rw [Critical.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  have hsp : (reprice B g).spent = ((leaves g).map (w B)).sum := by
    simp [reprice, Row.spent, Function.comp_def]
  change selected S g.1.p (w B g.1.p) + charge B S (leaves g) + _ ≤ w B g.1.p
  by_cases hp : g.1.p ∈ S
  · have hz : charge B S (leaves g) = 0 := by
      apply charge_zero
      intro q hq hmem
      have he : (q, w B q) ∈ (reprice B g).credits :=
        List.mem_map.mpr ⟨q, hq, rfl⟩
      exact hn g.1.p hp q hmem (Nat.dvd_of_mod_eq_zero (of_decide_eq_true (hv.2 (q, w B q) he)))
    simp [selected, hp, hz]
  · have hl := charge_le B S (leaves g)
    have hcap : (reprice B g).spent ≤ w B g.1.p := hv.1
    simp only [selected, ite_eq_right hp, Nat.zero_add, Row.slack]
    change _ + (w B g.1.p - (reprice B g).spent) ≤ _
    omega

private theorem charge_append (B : Nat) (S xs ys : List Nat) :
    charge B S (xs ++ ys) = charge B S xs + charge B S ys := by
  simp only [charge, List.map_append, List.sum_append]

private theorem groups_bound {gs : List Group} (hn : normal S)
    (hv : (gs.map (reprice B)).all Critical.ok = true) :
    charge B S (gs.flatMap vertices) + Count.cost S (gs.map (reprice B)) ≤
      capacitySum (gs.map (reprice B)) := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [List.map_cons, List.all_cons, Bool.and_eq_true] at hv
    have hg := row_bound (g := g) hn hv.1
    have ht := ih hv.2
    rw [List.flatMap_cons, charge_append, List.map_cons]
    simp only [Count.cost, capacitySum, List.map_cons, List.sum_cons] at ht ⊢
    change _ + ((if g.1.p ∈ S then 0 else (reprice B g).slack) + _) ≤ _
    omega

theorem allocation (hb : 0 < B) (hB : B ≤ 368000) (h : Local.Factors n S)
    (hc : Interval.Core S) (hv : (rows B).all Critical.ok = true) :
    Count.cost S (rows B) + 996000000000 * largeCount S + 1000000000000 * B <
      1000000000000 * S.length + cap B := by
  have hl := charge_lower hB h.nodup (coverage h hc)
  rw [charge_append] at hl
  have hu := groups_bound (gs := groups) (B := B) h.normal hv
  have he := charge_le B S extra
  have hs := strict hb hB h
  unfold cap rows
  omega

end Giuga.AppendixA.Enlarged
