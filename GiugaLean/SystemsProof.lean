import Systems
import SystemCheck

/-! These finite checks use Lean's compiled evaluator. Rebuilding requires
no external certificates. Each `native_decide` call adds a separate axiom
that relies on the Lean compiler and runtime. -/
namespace Giuga.Systems
open Giuga.Average
set_option maxHeartbeats 30000000

theorem checkedSmall : ∀ u ∈ smallRows, Checked u := checked (by native_decide)

theorem checkedHigh : ∀ u ∈ highRows, Checked u := checked (by native_decide)

end Giuga.Systems
#print axioms Giuga.Systems.checkedSmall
#print axioms Giuga.Systems.checkedHigh
