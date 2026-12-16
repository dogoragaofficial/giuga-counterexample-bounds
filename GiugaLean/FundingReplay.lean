import FundingCalc
import SystemsProof
import GraphBounds
import GraphSmallData
import GraphHighData

/-!
The four large evaluations of layer shares and vertex payments below use
`native_decide`. Each call introduces an axiom trusting the compiled result.
The relationships between the tests and the mathematical statements
are proved in FundingCalc and here.
-/
namespace Giuga.Funding

open Giuga.Product Giuga.Average Giuga.Systems
set_option maxHeartbeats 3000000

def paid (rs : List Row) (bs : List Pack) (vs : List Graph.Vertex) : Bool :=
  let a := balances rs bs
  vs.all (fun v => decide (v.p ≠ 1) && decide (v.crt ≤ read a v.p))

theorem paid_ok {rs : List Row} {bs : List Pack} {vs : List Graph.Vertex}
    (hc : ∀ u ∈ rs, Checked u) (hp : paid rs bs vs = true) :
    ∀ v ∈ vs, v.crt ≤ allocated rs (bs.map Pack.layer) log v.p := by
  intro v hv
  have he := List.all_eq_true.mp hp v hv
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he
  exact Nat.le_trans he.2 (balances_le hc bs he.1)

theorem small_alloc {ps : List Nat} (h : ps.Nodup) : Allocation ps smallRows smallLayers :=
  allocation (bs := smallPacks) (by native_decide) h

theorem high_alloc {ps : List Nat} (h : ps.Nodup) : Allocation ps highRows highLayers :=
  allocation (bs := highPacks) (by native_decide) h

theorem small_credits : ∀ p ∈ Graph.Small.w.pool,
    Graph.Small.w.crt p ≤ allocated smallRows smallLayers log p :=
  Graph.crt_bound (rows := Graph.Small.rows) (lookup := Graph.Small.lookup)
    (size := Graph.Small.size) (f := allocated smallRows smallLayers log)
    (paid_ok (bs := smallPacks) checkedSmall (by native_decide))

theorem high_credits : ∀ p ∈ Graph.High.w.pool,
    Graph.High.w.crt p ≤ allocated highRows highLayers log p :=
  Graph.crt_bound (rows := Graph.High.rows) (lookup := Graph.High.lookup)
    (size := Graph.High.size) (f := allocated highRows highLayers log)
    (paid_ok (bs := highPacks) checkedHigh (by native_decide))

end Giuga.Funding
