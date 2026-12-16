import KernelPolyBlocks0
import KernelPolyBlocks1
import KernelPolyBlocks2
import KernelPolyBlocks3
import KernelPolyBlocks4
import KernelPolyBlocks5
import KernelPolyBlocks6
import KernelPolyBlocks7
import KernelPolyBlocks8

/-! Polynomial credit bounds for every vertex in both graph designs.
For the two rules used at a given prime, see KernelPolyCore.lean.
Rebuild the witnesses with generate_poly_credit.py. -/
namespace Giuga.Strengthened.Poly
open Giuga.Polynomial Giuga.Heights Giuga.Graph
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem allBlocks : Bound Small.rows ∧ Bound High.rows :=
  (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    block0 block1) block2) block3) block4) block5) block6) block7) block8) block9) block10) block11) block12) block13) block14) block15) block16) block17) block18) block19) block20) block21) block22) block23) block24) block25) block26) block27) block28) block29) block30) block31) block32) block33) block34) block35) block36) block37) block38) block39) block40) block41) block42) block43) block44) block45) block46) block47) block48) block49) block50) block51) block52) block53) block54) block55) block56) block57) block58) block59) block60) block61) block62) block63) block64) block65) block66) block67) block68) block69) block70) block71) block72) block73) block74) block75) block76) block77) block78) block79) block80) block81) block82) block83) block84) block85) block86) block87) block88) block89) block90) block91) block92) block93) block94) block95) block96) block97) block98) block99) block100) block101) block102) block103) block104) block105) block106) block107) block108) block109) block110) block111) block112) block113) block114) block115) block116) block117) block118) block119) block120) block121) block122) block123) block124) block125) block126) block127) block128) block129) block130) block131) block132) block133)

theorem small₀ : ∀ p ∈ Small.w.pool, Small.w.g₀ p ≤ credit ws0 p :=
  g₀_bound (lookup := Small.lookup) (size := Small.size) (f := credit ws0)
    (fun v hv => (allBlocks.1 v hv).1)

theorem small₁ : ∀ p ∈ Small.w.pool, Small.w.g₁ p ≤ credit ws1 p :=
  g₁_bound (lookup := Small.lookup) (size := Small.size) (f := credit ws1)
    (fun v hv => (allBlocks.1 v hv).2)

theorem high₀ : ∀ p ∈ High.w.pool, High.w.g₀ p ≤ credit ws0 p :=
  g₀_bound (lookup := High.lookup) (size := High.size) (f := credit ws0)
    (fun v hv => (allBlocks.2 v hv).1)

theorem high₁ : ∀ p ∈ High.w.pool, High.w.g₁ p ≤ credit ws1 p :=
  g₁_bound (lookup := High.lookup) (size := High.size) (f := credit ws1)
    (fun v hv => (allBlocks.2 v hv).2)

end Giuga.Strengthened.Poly

#print axioms Giuga.Strengthened.Poly.small₀
#print axioms Giuga.Strengthened.Poly.small₁
#print axioms Giuga.Strengthened.Poly.high₀
#print axioms Giuga.Strengthened.Poly.high₁
