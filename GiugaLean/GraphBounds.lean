import Graph

namespace Giuga.Graph
open Giuga.Product
variable {rows : List Vertex} {lookup : Nat → Edge} {size : Nat}
  {f : Nat → Nat}

theorem lookup_mem {p : Nat} (h : p ∈ rows.map Vertex.p) :
    lookupRow rows p ∈ rows ∧ (lookupRow rows p).p = p := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  unfold lookupRow
  cases he : rows.find? (fun w => w.p == v.p) with
  | none => exact (List.find?_eq_none.mp he v hv (by simp)).elim
  | some r =>
    have hb : (r.p == v.p) = true := List.find?_some (p := fun w : Vertex => w.p == v.p) he
    exact ⟨List.mem_of_find?_eq_some he, eq_of_beq hb⟩

theorem crt_bound (h : ∀ v ∈ rows, v.crt ≤ f v.p) :
    ∀ p ∈ (weights rows lookup size).pool, (weights rows lookup size).crt p ≤ f p := by
  intro p hp
  obtain ⟨hr,he⟩ := lookup_mem (rows := rows) hp
  exact Nat.le_trans (h _ hr) (Nat.le_of_eq (congrArg f he))

theorem g₀_bound (h : ∀ v ∈ rows, v.g₀ ≤ f v.p) :
    ∀ p ∈ (weights rows lookup size).pool, (weights rows lookup size).g₀ p ≤ f p := by
  intro p hp
  obtain ⟨hr,he⟩ := lookup_mem (rows := rows) hp
  exact Nat.le_trans (h _ hr) (Nat.le_of_eq (congrArg f he))

theorem g₁_bound (h : ∀ v ∈ rows, v.g₁ ≤ f v.p) :
    ∀ p ∈ (weights rows lookup size).pool, (weights rows lookup size).g₁ p ≤ f p := by
  intro p hp
  obtain ⟨hr,he⟩ := lookup_mem (rows := rows) hp
  exact Nat.le_trans (h _ hr) (Nat.le_of_eq (congrArg f he))

end Giuga.Graph
