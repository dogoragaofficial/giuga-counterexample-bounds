import KernelFund
import KernelVertices
import KernelLedger
import KernelOrder
import KernelAllocation
import KernelSystemsProof
import SecondGraph

/-!
The kernel checks every vertex, the edge labels and both total budgets.
The two funding arguments also use the kernel proofs of ordering and
allocation. KernelFund verifies individual payments. KernelSystemsProof
verifies both lists of mixed congruence systems, including the positivity
proofs used to bound the logarithms of the black entries.
-/
namespace Giuga.Strengthened
open Giuga.Product Giuga.Graph Giuga.Systems Giuga.Average Giuga.Funding

set_option exponentiation.threshold 65536

variable {rows : List Vertex} {lookup : Nat → Edge} {size : Nat}

private theorem lookup_exact {v : Vertex} (h : v ∈ rows) (hd : (rows.map Vertex.p).Nodup) :
    lookupRow rows v.p = v := by
  induction rows with
  | nil => simp at h
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp h with he | ht
    · subst v; simp [lookupRow]
    · have hne : r.p ≠ v.p := by
        intro he
        exact hd.1 (List.mem_map.mpr ⟨v, ht, he.symm⟩)
      simpa [lookupRow, hne] using ih ht hd.2

private theorem spare_total (hd : (rows.map Vertex.p).Nodup) :
    total (weights rows lookup size).pool (weights rows lookup size).spare =
      total rows Vertex.spare := by
  change ((rows.map Vertex.p).map (fun p => (lookupRow rows p).spare)).sum = _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact congrArg Vertex.spare (lookup_exact hv hd)

private theorem checked_of {d : Design}
    (hp : (weights rows lookup size).pool = Giuga.Pool.primes)
    (he : (weights rows lookup size).edges.all edgeOK = true)
    (hr : rows.all (rowOK d lookup size) = true)
    (hb : budgetOK d rows lookup size = true) :
    Graph.Checked d (weights rows lookup size) := by
  have hd : (rows.map Vertex.p).Nodup := by
    change (weights rows lookup size).pool.Nodup
    rw [hp]
    exact Giuga.Pool.distinct
  constructor
  · intro n S hn hc p h hx
    rw [hp]
    exact Giuga.Pool.coverage hn hc p h hx
  · intro e hm
    unfold Edge.valid
    exact of_decide_eq_true (List.all_eq_true.mp he e hm)
  · intro p _
    rw [D]
    exact Giuga.LogFloor.upperLog_bound p
  · intro p h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (show p ∈ rows.map Vertex.p from h)
    have hrow := List.all_eq_true.mp hr v hv
    unfold rowOK at hrow
    obtain ⟨hnd, hs, hw⟩ := of_decide_eq_true hrow
    have hc : total v.ids (fun i => (lookup i).charge v.p) ≤
        incident (weights rows lookup size).edges v.p := by
      change _ ≤ (((List.range size).map lookup).map (fun e => e.charge v.p)).sum
      rw [List.map_map]
      exact total_subset _ hnd (fun i hi => List.mem_range.mpr (hs i hi))
    simp only [weights, lookup_exact hv hd] at hc ⊢
    exact Nat.le_trans hw (Nat.add_le_add_left hc _)
  · rw [spare_total hd]
    exact of_decide_eq_true hb

theorem smallChecked : Graph.Checked small Small.w :=
  checked_of (rows := Small.rows) (lookup := Small.lookup) (size := Small.size)
    Second.smallPool small_edges smallVertices small_budget

theorem highChecked : Graph.Checked high High.w :=
  checked_of (rows := High.rows) (lookup := High.lookup) (size := High.size)
    Second.highPool high_edges highVertices high_budget

theorem smallFunding : ∃ rows as lg, Tables small Small.w rows as lg :=
  ⟨smallRows, smallLayers, log, Systems.Kernel.checkedSmall,
    by decide +kernel, by decide +kernel, Strengthened.small_order, small_powers,
    small_white,
    fun u hu p hp => LogFloor.rawLower_bound ((Systems.Kernel.checkedSmall u hu).pos p hp),
    Strengthened.small_alloc
      (Second.smallPool.symm ▸ Giuga.Pool.distinct), Fund.small_credits⟩

theorem highFunding : ∃ rows as lg, Tables high High.w rows as lg :=
  ⟨highRows, highLayers, log, Systems.Kernel.checkedHigh,
    by decide +kernel, by decide +kernel, Strengthened.high_order, high_powers,
    high_white,
    fun u hu p hp => LogFloor.rawLower_bound ((Systems.Kernel.checkedHigh u hu).pos p hp),
    Strengthened.high_alloc
      (Second.highPool.symm ▸ Giuga.Pool.distinct), Fund.high_credits⟩

end Giuga.Strengthened

#print axioms Giuga.Strengthened.smallChecked
#print axioms Giuga.Strengthened.highChecked
#print axioms Giuga.Strengthened.smallFunding
#print axioms Giuga.Strengthened.highFunding
