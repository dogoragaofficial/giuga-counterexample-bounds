import Local
import Product

/-!
A short sieve and a common counting argument for the second prime bound.
We never need a list of all primes in the interval.
-/
namespace Giuga.Second
open Product

variable {ps : List Nat} {n : Nat}

/-- The odd integers strictly between 740000 and 740189. -/
def oddWindow : List Nat := (List.range 94).map (fun i => 740001 + 2*i)

theorem inWindow (h : Local.Factors n ps) (hs : ∀ p ∈ ps, p < 740189) :
    tail ps ⊆ oddWindow := by
  intro p hp
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hp
  have hlo : 740000 < p := of_decide_eq_true ht
  have hhi := hs p hm
  have ho := h.odd p hm
  exact List.mem_map.mpr ⟨(p-740001)/2, List.mem_range.mpr (by omega), by omega⟩

private def trial : List Nat :=
  [3, 5, 7, 11, 13, 19, 31, 41, 67, 73, 107, 127, 223, 307, 499, 643, 659]

private def passes (p : Nat) : Bool :=
  decide ((p-1) % 5 ≠ 0 ∧ (p-1) % 7 ≠ 0 ∧ (p-1) % 13 ≠ 0) &&
  trial.all (fun d => decide (p % d ≠ 0))

private def six : List Nat := [740023, 740053, 740059, 740087, 740099, 740123]

private theorem screened : oddWindow.filter passes = six := by decide +kernel

/-- A list of distinct numbers drawn from a second list has product
dividing the second product. Consume the matching entry at each step. -/
private theorem subproduct {xs ys : List Nat} (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.prod ∣ ys.prod := by
  induction xs generalizing ys with
  | nil => exact Nat.one_dvd _
  | cons p xs ih =>
    obtain ⟨ha, hb⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Local.prod_erase (hs List.mem_cons_self)]
    apply Nat.mul_dvd_mul_left
    apply ih hb
    intro q hq
    have hne : q ≠ p := fun e => ha (e ▸ hq)
    exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem _ hq))

/-- The actual six-factor product fits in 117 bits. -/
theorem screen (h : Local.Factors n ps) (hw : tail ps ⊆ oddWindow)
    (hc : Interval.Core ps) :
    (tail ps).length ≤ 6 ∧ (tail ps).prod < 2 ^ 117 := by
  have htrial : ∀ d ∈ trial, 2 ≤ d ∧ d < 740000 := by
    have ht : trial.all (fun d => decide (2 ≤ d ∧ d < 740000)) = true := by decide +kernel
    exact fun d hd => of_decide_eq_true (List.all_eq_true.mp ht d hd)
  have hs : tail ps ⊆ six := by
    rw [← screened]
    intro p hp
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hp
    have hlo : 740000 < p := of_decide_eq_true ht
    refine List.mem_filter.mpr ⟨hw hp, ?_⟩
    rw [passes, Bool.and_eq_true]
    refine ⟨decide_eq_true
      ⟨h.compat 5 hc.1 p hm (by omega), h.compat 7 hc.2.1 p hm (by omega),
       h.compat 13 hc.2.2 p hm (by omega)⟩, List.all_eq_true.mpr ?_⟩
    intro d hd
    exact decide_eq_true ((h.prime p hm).2 d (htrial d hd).1
      (Nat.lt_trans (htrial d hd).2 hlo))
  have hn : (tail ps).Nodup := h.nodup.sublist List.filter_sublist
  exact ⟨hn.length_le_of_subset hs,
    Nat.lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < six.prod) (subproduct hn hs))
      (by decide : six.prod < 2^117)⟩

/-- Ceiling of the scaled reciprocal. The two certificate families use
different scales. Both pay for the exact same cofactor sum. -/
def fee (a p : Nat) := (a+p-1)/p

private theorem coversTerm {p : Nat} (hp : 0 < p) (a n : Nat) :
    a * (n/p) ≤ n * fee a p := by
  have hm := Nat.mod_lt (a+p-1) hp
  have he := Nat.mod_add_div (a+p-1) p
  have hceil : a ≤ p * fee a p := by unfold fee; omega
  calc
    _ ≤ (p * fee a p) * (n/p) := Nat.mul_le_mul_right _ hceil
    _ = (p * (n/p)) * fee a p := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n p)

private theorem separate (xs : List Nat) (f : Nat → Nat) :
    total xs f = total (low xs) f + total (tail xs) f := by
  unfold low tail
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : p ≤ 740000
    · simp [h, Nat.not_lt_of_le h, ih, Nat.add_assoc]
    · simp [h, Nat.lt_of_not_ge h, ih, Nat.add_left_comm]

/-- If the small factors contribute at most k/740000, the remaining
factors must be more numerous than 740000 - k. -/
theorem pressure (h : Local.Factors n ps)
    (hr : n < total ps (fun p => n/p)) {a k : Nat} (ha : 0 < a)
    (hc : 740000 * total (low ps) (fee a) ≤ k * a) :
    740000 < k + (tail ps).length := by
  have ht := tail_cost (tail ps) n (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have hc' : a * total (low ps) (fun p => n/p) ≤ n * total (low ps) (fee a) := by
    rw [← total_mul, ← total_mul]
    exact total_le fun p hp => coversTerm (h.divisors p (List.mem_filter.mp hp).1).1 a n
  have hl : 740000 * total (low ps) (fun p => n/p) ≤ k * n := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = 740000 * (a * total (low ps) (fun p => n/p)) := by ac_rfl
      _ ≤ 740000 * (n * total (low ps) (fee a)) := Nat.mul_le_mul_left _ hc'
      _ = n * (740000 * total (low ps) (fee a)) := by ac_rfl
      _ ≤ n * (k * a) := Nat.mul_le_mul_left _ hc
      _ = _ := by ac_rfl
  apply Nat.lt_of_not_ge
  intro hle
  have hb := Nat.add_le_add hl ht
  rw [← Nat.mul_add, ← separate, ← Nat.add_mul] at hb
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 740000))
    (Nat.le_trans hb (Nat.mul_le_mul_right n hle))

end Giuga.Second
