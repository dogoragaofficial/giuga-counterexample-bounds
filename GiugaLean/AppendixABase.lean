import AppendixAProducts
import Allocation

namespace Giuga.AppendixA
open Giuga.Count Giuga.Critical
set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

def ceiling := 146196220676
def cheap (rs : List Row) := (rs.map Row.slack).filter (fun x => decide (x ≤ ceiling))

private def radix : Nat → List Nat → List Nat
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | k+1, x::y::xs =>
    let ps := x::y::xs
    let low := fun (t : Nat) => !(t.testBit k)
    radix k (ps.filter low) ++ radix k (ps.filter (fun t => !low t))

private theorem radixPerm (k : Nat) (xs : List Nat) : (radix k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    match xs with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | x::y::ys =>
      rw [radix]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def ordered : Nat → List Nat → Bool
  | _, [] => true
  | a, x::xs => decide (a ≤ x) && ordered x xs

private theorem sortedAux {xs : List Nat} {a : Nat} (h : ordered a xs = true) :
    (∀ x ∈ xs, a ≤ x) ∧ xs.Pairwise (· ≤ ·) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, ht⟩ := ih h.2
    exact ⟨List.forall_mem_cons.mpr ⟨h.1, fun p hp => Nat.le_trans h.1 (hl p hp)⟩,
      List.pairwise_cons.mpr ⟨hl, ht⟩⟩

theorem exactCosts : (cheap rows).Perm baseCosts := by
  have h : radix 38 (cheap rows) = baseCosts := by decide +kernel
  rw [← h]
  exact (radixPerm _ _).symm

def sf (a : Nat) (xs : List Nat) := (xs.map (fun x => a - x)).sum

private theorem sfCheap (rs : List Row) {a : Nat} (ha : a ≤ ceiling) :
    sf a (cheap rs) = shortfall a rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.slack ≤ ceiling
    · simp [sf, cheap, h, shortfall] at ih ⊢
      exact ih
    · have he : a - r.slack = 0 := by omega
      simp [sf, cheap, h, shortfall, he] at ih ⊢
      exact ih

private theorem sfPerm {xs ys : List Nat} (h : xs.Perm ys) (a : Nat) : sf a xs = sf a ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sf, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  | swap x y xs => simp only [sf, List.map_cons, List.sum_cons, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sfZero {xs : List Nat} {a : Nat} (ha : ∀ x ∈ xs, a ≤ x) : sf a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp ha
    change (a - x) + sf a xs = 0
    rw [ih ht]; omega

private theorem price (xs : List Nat) (h : xs.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ xs, x ≤ ceiling) (lo k : Nat) (hl : lo ≤ ceiling)
    (hs : ∀ x ∈ xs, lo ≤ x) :
    ∃ a, lo ≤ a ∧ a ≤ ceiling ∧ (xs.take k).sum + sf a xs ≤ a * k := by
  induction xs generalizing lo k with
  | nil => exact ⟨lo, Nat.le_refl _, hl, by simp [sf]⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨lo, Nat.le_refl _, hl, by rw [sfZero hs]; simp⟩
    | succ k =>
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
      obtain ⟨hxb, htb⟩ := List.forall_mem_cons.mp hb
      obtain ⟨a, hxa, hac, he⟩ := ih ht htb x k hxb hx
      refine ⟨a, Nat.le_trans (hs x List.mem_cons_self) hxa, hac, ?_⟩
      rw [List.take_succ_cons, List.sum_cons, Nat.mul_succ]
      change x + (xs.take k).sum + (a - x + sf a xs) ≤ _
      omega

theorem originalCost (S : List Nat) :
    (baseCosts.take (missing S rows)).sum ≤ Count.cost S rows := by
  have hsort := (sortedAux (by decide +kernel : ordered 0 baseCosts = true)).2
  have perm := exactCosts.symm
  have hb : ∀ x ∈ baseCosts, x ≤ ceiling := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (perm.mem_iff.mp hx)).2
  obtain ⟨a, _, ha, he⟩ := price _ hsort hb 0 (missing S rows) (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  rw [sfPerm perm, sfCheap _ ha] at he
  have hs := shortfall_bound S rows a
  omega

theorem baseBudget (S : List Nat) (p : Parameters)
    (hk : S.length ≤ 8135 + p.h)
    (hc : Count.cost S rows + 996000000000 * largeCount S + 321053000000000000 <
      1000000000000 * S.length + 312918294888153685) :
    cost baseCosts (missing S rows) (largeCount S) < base p := by
  have hb := originalCost S
  unfold cost base
  omega

#print axioms exactCosts
#print axioms baseBudget
end Giuga.AppendixA
