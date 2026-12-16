import Graph
import Tables

/-!
# Verifying the graph's polynomial credits

A direct scan of all rules for every vertex would take more than a billion
comparisons. Instead, accumulate credits by prime index in an array. The
calculation is a lower bound even for out-of-range indices, where updates
are ignored. No indexing convention or uniqueness of triggers is assumed.
-/
namespace Giuga.GraphPoly
open Polynomial Graph

def entry (a : Array Nat) (p : Nat) := a[p]?.getD 0

def deposit (a : Array Nat) (i v : Nat) := a.modify i (· + v)

theorem entry_deposit (a : Array Nat) (i v p : Nat) :
    entry (deposit a i v) p ≤ entry a p + (if p = i then v else 0) := by
  unfold entry deposit
  rw [Array.getElem?_modify]
  by_cases h : i = p
  · subst i
    cases a[p]? <;> simp
  · simp [h, Ne.symm h]

def addRule (a : Array Nat) (w : Rule) :=
  deposit (deposit a w.r (2 * w.b * w.L)) w.q (w.e * w.t * w.L)

theorem entry_addRule (a : Array Nat) (w : Rule) (p : Nat) :
    entry (addRule a w) p ≤ entry a p + w.credit p := by
  unfold addRule Rule.credit
  rw [← Nat.add_assoc]
  apply Nat.le_trans (entry_deposit _ _ _ _)
  exact Nat.add_le_add_right (entry_deposit _ _ _ _) _

theorem entry_fold (a : Array Nat) (ws : List Rule) (p : Nat) :
    entry (ws.foldl addRule a) p ≤ entry a p + credit ws p := by
  induction ws generalizing a with
  | nil => simp [credit]
  | cons w ws ih =>
    rw [List.foldl_cons]
    have hc : credit (w :: ws) p = w.credit p + credit ws p := by simp [credit]
    rw [hc, ← Nat.add_assoc]
    exact Nat.le_trans (ih _) (Nat.add_le_add_right (entry_addRule _ _ _) _)

def table (ws : List Rule) := ws.foldl addRule (Array.replicate 740001 0)

theorem entry_table (ws : List Rule) (p : Nat) : entry (table ws) p ≤ credit ws p := by
  have hz : entry (Array.replicate 740001 0) p = 0 := by
    rw [entry, Array.getElem?_replicate]
    split <;> rfl
  unfold table
  apply Nat.le_trans (entry_fold _ _ _)
  rw [hz, Nat.zero_add]
  exact Nat.le_refl _

def check (rows : List Vertex) (ws0 ws1 : List Rule) : Bool :=
  let a := table ws0
  let b := table ws1
  rows.all fun v => decide (v.g₀ ≤ entry a v.p) && decide (v.g₁ ≤ entry b v.p)

theorem sound {rows : List Vertex} {ws0 ws1 : List Rule}
    (h : check rows ws0 ws1 = true) :
    (∀ v ∈ rows, v.g₀ ≤ credit ws0 v.p) ∧ (∀ v ∈ rows, v.g₁ ≤ credit ws1 v.p) := by
  have h' := List.all_eq_true.mp h
  constructor
  · intro v hv
    exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (h' v hv)).1) (entry_table _ _)
  · intro v hv
    exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (h' v hv)).2) (entry_table _ _)

end Giuga.GraphPoly
