import PolyCredits
import GraphBounds
import GraphSmallData
import GraphHighData

/-!
The two large concrete checks below use Lean's native evaluator.
The implications from the checks to inequalities for every vertex are
ordinary kernel-checked proofs, including all array and lookup reasoning.
-/
namespace Giuga.GraphPoly
open Polynomial Heights Graph

theorem smallCheck : check Small.rows ws0 ws1 = true := by native_decide
theorem highCheck : check High.rows ws0 ws1 = true := by native_decide

theorem small₀ : ∀ p ∈ Small.w.pool, Small.w.g₀ p ≤ credit ws0 p :=
  g₀_bound (lookup := Small.lookup) (size := Small.size) (f := credit ws0) (sound smallCheck).1

theorem small₁ : ∀ p ∈ Small.w.pool, Small.w.g₁ p ≤ credit ws1 p :=
  g₁_bound (lookup := Small.lookup) (size := Small.size) (f := credit ws1) (sound smallCheck).2

theorem high₀ : ∀ p ∈ High.w.pool, High.w.g₀ p ≤ credit ws0 p :=
  g₀_bound (lookup := High.lookup) (size := High.size) (f := credit ws0) (sound highCheck).1

theorem high₁ : ∀ p ∈ High.w.pool, High.w.g₁ p ≤ credit ws1 p :=
  g₁_bound (lookup := High.lookup) (size := High.size) (f := credit ws1) (sound highCheck).2

end Giuga.GraphPoly
