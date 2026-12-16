import Funding

/-!
The encoded vertex row carries the prime supplied by its input list.
The fields packed in the integer cannot change that label.  Proving this once
allows both branches to use the kernel's proof of coverage and distinctness,
without running a native equality check over either complete vertex list.
-/

namespace Giuga.Second
open Giuga.Graph Giuga.Product Giuga.Average Giuga.Systems Giuga.Funding

theorem labels (ps : List Nat) (z : Nat) :
    (decodeRows ps z).map Vertex.p = ps := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    rw [decodeRows, List.map_cons]
    exact congrArg (List.cons p) (ih _)

private theorem stitch {l r : List Vertex} {u v : List Nat}
    (hl : l.map Vertex.p = u) (hr : r.map Vertex.p = v) :
    (l ++ r).map Vertex.p = u ++ v := by
  rw [List.map_append, hl, hr]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- The ledgers and the prime pool each use 134 matching chunks.
Split their concatenations before unfolding any packed data. -/
open Giuga.Graph.Small in
theorem smallPool : w.pool = Giuga.Pool.primes := by
  change rows.map Vertex.p = Giuga.Pool.primes
  unfold rows Giuga.Pool.primes
  iterate 133
    refine stitch ?_ ?_
  all_goals exact labels _ _

open Giuga.Graph.High in
theorem highPool : w.pool = Giuga.Pool.primes := by
  change rows.map Vertex.p = Giuga.Pool.primes
  unfold rows Giuga.Pool.primes
  iterate 133
    refine stitch ?_ ?_
  all_goals exact labels _ _

theorem smallChecked : Graph.Checked small Small.w := Small.checked smallPool

theorem highChecked : Graph.Checked high High.w := High.checked highPool

theorem smallFunding : ∃ rows as lg, Tables small Small.w rows as lg :=
  ⟨smallRows, smallLayers, log, checkedSmall,
    by decide +kernel, by decide +kernel, small_order, small_powers,
    small_white, small_black, small_alloc (smallPool.symm ▸ Giuga.Pool.distinct), small_credits⟩

theorem highFunding : ∃ rows as lg, Tables high High.w rows as lg :=
  ⟨highRows, highLayers, log, checkedHigh,
    by decide +kernel, by decide +kernel, high_order, high_powers,
    high_white, high_black, high_alloc (highPool.symm ▸ Giuga.Pool.distinct), high_credits⟩

end Giuga.Second

#print axioms Giuga.Second.smallPool
#print axioms Giuga.Second.highPool
