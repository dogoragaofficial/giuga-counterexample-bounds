import GraphBounds
import GraphSmallData
import GraphHighData

/-!
Numerical checks of both doubled flow graphs at 740000. Each row lists
distinct indices of incident edges, evaluated against the common edge
array. The charge from that list is bounded by the full incident sum,
even if the list omits some edges. This allows verification in time
roughly proportional to the size of the data. The numerical checks in
this module use Lean's native compiler.
-/

namespace Giuga.Graph
open Giuga.Product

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

/-- The input rows use indices only. The charge routine checks the two endpoints. -/
def rowOK (d : Design) (get : Nat → Edge) (n : Nat) (v : Vertex) : Bool :=
  decide (v.ids.Nodup ∧ (∀ i ∈ v.ids, i < n) ∧
    2 * (recip v.p + d.coeff * Giuga.LogFloor.upperLog v.p) ≤
    2 * (d.alpha * v.g₀ + d.beta * v.g₁ + 2 * d.mu * v.crt) +
    v.spare + total v.ids (fun i => (get i).charge v.p))

def edgeOK (e : Edge) : Bool := decide (e.p < e.q ∧ (e.q - 1) % e.p = 0)

def budgetOK (d : Design) (rs : List Vertex) (get : Nat → Edge) (n : Nat) : Bool :=
  decide (2 * d.cost + total rs Vertex.spare +
    total (weights rs get n).edges Edge.price ≤ d.numerator)

private theorem checked_of {d : Design}
    (hp : (weights rows lookup size).pool = Giuga.Pool.primes)
    (he : (weights rows lookup size).edges.all edgeOK = true)
    (hr : rows.all (rowOK d lookup size) = true)
    (hb : budgetOK d rows lookup size = true) :
    Checked d (weights rows lookup size) := by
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

namespace Small

theorem pool_eq : w.pool = Giuga.Pool.primes := by native_decide
theorem pool_nodup : w.pool.Nodup := pool_eq.symm ▸ Giuga.Pool.distinct

theorem checked (hp : w.pool = Giuga.Pool.primes) : Checked small w :=
  checked_of (rows := rows) (lookup := lookup) (size := size) (d := small)
    hp (by native_decide) (by native_decide) (by native_decide)

end Small

namespace High

theorem pool_eq : w.pool = Giuga.Pool.primes := by native_decide
theorem pool_nodup : w.pool.Nodup := pool_eq.symm ▸ Giuga.Pool.distinct

theorem checked (hp : w.pool = Giuga.Pool.primes) : Checked high w :=
  checked_of (rows := rows) (lookup := lookup) (size := size) (d := high)
    hp (by native_decide) (by native_decide) (by native_decide)

end High
end Giuga.Graph
