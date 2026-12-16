import FundingCalc
import Systems

/-!
Use the existing allocation soundness theorem, reducing every packed
layer's divisibility and total-payment test in the kernel.
-/
namespace Giuga.Strengthened
open Giuga.Funding Giuga.Average Giuga.Systems
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

theorem small_alloc {ps : List Nat} (h : ps.Nodup) : Allocation ps smallRows smallLayers :=
  allocation (bs := smallPacks) (by decide +kernel) h

theorem high_alloc {ps : List Nat} (h : ps.Nodup) : Allocation ps highRows highLayers :=
  allocation (bs := highPacks) (by decide +kernel) h

end Giuga.Strengthened

#print axioms Giuga.Strengthened.small_alloc
#print axioms Giuga.Strengthened.high_alloc
