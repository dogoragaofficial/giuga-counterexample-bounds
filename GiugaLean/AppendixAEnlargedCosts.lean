import AppendixAEnlargedAllocation
import AppendixABase

/-!
The shortfall argument of AppendixABase.lean with a variable maximum
slack and an arbitrary row list. A radix permutation verifies the exact
multiset, including repetitions, up to each table's final entry.
-/
namespace Giuga.AppendixA.Enlarged
open Giuga.Count

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

def small (c : Nat) (rs : List Row) := (rs.map Row.slack).filter (fun x => decide (x ≤ c))

def radix : Nat → List Nat → List Nat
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

def ordered : Nat → List Nat → Bool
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

variable {c : Nat}

private theorem sfCheap (rs : List Row) {a : Nat} (ha : a ≤ c) :
    sf a (small c rs) = shortfall a rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.slack ≤ c
    · simp [sf, small, h, shortfall] at ih ⊢
      exact ih
    · have he : a - r.slack = 0 := by omega
      simp [sf, small, h, shortfall, he] at ih ⊢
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
    (hb : ∀ x ∈ xs, x ≤ c) (lo k : Nat) (hl : lo ≤ c)
    (hs : ∀ x ∈ xs, lo ≤ x) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ (xs.take k).sum + sf a xs ≤ a * k := by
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

theorem prefix_le {xs : List Nat} {rs : List Row}
    (hs : ordered 0 xs = true) (heq : radix 39 (small c rs) = xs) (S : List Nat) :
    (xs.take (missing S rs)).sum ≤ Count.cost S rs := by
  have perm : xs.Perm (small c rs) := heq ▸ radixPerm 39 (small c rs)
  have hb : ∀ x ∈ xs, x ≤ c := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (perm.mem_iff.mp hx)).2
  obtain ⟨a, _, ha, he⟩ := price _ (sortedAux hs).2 hb 0 (missing S rs) (Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)
  rw [sfPerm perm, sfCheap _ ha] at he
  have h := shortfall_bound S rs a
  omega

/-- All data required to turn an enlarged allocation into the second
budget of (24). Equality in the capacity field also checks the reserve. -/
structure Certificate (B K c : Nat) (par : Parameters) : Prop where
  positive : 0 < B
  upper : B ≤ 368000
  valid : (rows B).all Critical.ok = true
  capacity : 1000000000000 * K + cap B = 1000000000000 * B + par.reserve
  sorted : ordered 0 par.costs = true
  exactCosts : radix 39 (small c (rows B)) = par.costs

theorem budget {n B K : Nat} {S : List Nat} {par : Parameters}
    (cert : Certificate B K c par) (h : Local.Factors n S)
    (hc : Interval.Core S) (hk : S.length ≤ K) :
    AppendixA.cost par.costs (Reference.primes.filter (fun p => decide (p ∉ S))).length
      (largeCount S) < par.reserve := by
  have hb := allocation cert.positive cert.upper h hc cert.valid
  have he := cert.capacity
  have hl := prefix_le cert.sorted cert.exactCosts S
  rw [← missing_eq B]
  unfold AppendixA.cost
  omega

end Giuga.AppendixA.Enlarged
