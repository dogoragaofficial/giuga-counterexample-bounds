import KernelBlocksSmall
import KernelBlocksHigh

/-!
Recompute both graph budgets and all edge tests by kernel reduction.
Each block contains at most 256 records. The displayed subtotals are
hints only. The kernel checks each hint and the concatenation proof.
Reconstruct this file with generate_ledger.py in the same folder.
-/
namespace Giuga.Strengthened
open Giuga.Graph Giuga.Product

private theorem enumerate (es : Array Edge) :
    (List.range es.size).map (getEdge es) = es.toList := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    have hi : i < es.size := by simpa using h
    simp [getEdge, hi]

private theorem actual {vs : List Vertex} {es : List Edge} :
    (weights vs (getEdge es.toArray) es.toArray.size).edges = es := by
  change (List.range es.toArray.size).map (getEdge es.toArray) = es
  rw [enumerate, List.toList_toArray]

private theorem together {α : Type} {xs ys : List α} {f : α → Nat} {a b : Nat}
    (h : total xs f = a) (k : total ys f = b) : total (xs ++ ys) f = a+b := by
  unfold total at *
  rw [List.map_append, List.sum_append, h, k]

private theorem edgesTogether {xs ys : List Edge} {a b : Nat}
    (h : xs.all edgeOK = true ∧ total xs Edge.price = a)
    (k : ys.all edgeOK = true ∧ total ys Edge.price = b) :
    (xs ++ ys).all edgeOK = true ∧ total (xs ++ ys) Edge.price = a+b :=
  ⟨by simp only [List.all_append, h.1, k.1, Bool.and_self], together h.2 k.2⟩

private def ledgerFacts (d : Design) (vs : List Vertex) (arr : Array Edge) : Prop :=
  (weights vs (getEdge arr) arr.size).edges.all edgeOK = true ∧
    budgetOK d vs (getEdge arr) arr.size = true

private theorem closeLedger {d : Design} {vs : List Vertex} {es : List Edge} {a b : Nat}
    (hs : total vs Vertex.spare = a) (he : es.all edgeOK = true ∧ total es Edge.price = b)
    (bound : 2 * d.cost + a + b ≤ d.numerator) :
    ledgerFacts d vs es.toArray := by
  unfold ledgerFacts
  constructor
  · rw [actual]
    exact he.1
  · unfold budgetOK
    rw [decide_eq_true_eq, actual, hs, he.2]
    exact bound

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option Elab.async false

section
open Giuga.Graph.Small

open Giuga.Strengthened.Blocks

private theorem smallLedger : ledgerFacts small rows ledger := by
  have hr := (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    smallR0 smallR1) smallR2) smallR3) smallR4) smallR5) smallR6) smallR7) smallR8) smallR9) smallR10) smallR11) smallR12) smallR13) smallR14) smallR15) smallR16) smallR17) smallR18) smallR19) smallR20) smallR21) smallR22) smallR23) smallR24) smallR25) smallR26) smallR27) smallR28) smallR29) smallR30) smallR31) smallR32) smallR33) smallR34) smallR35) smallR36) smallR37) smallR38) smallR39) smallR40) smallR41) smallR42) smallR43) smallR44) smallR45) smallR46) smallR47) smallR48) smallR49) smallR50) smallR51) smallR52) smallR53) smallR54) smallR55) smallR56) smallR57) smallR58) smallR59) smallR60) smallR61) smallR62) smallR63) smallR64) smallR65) smallR66) smallR67) smallR68) smallR69) smallR70) smallR71) smallR72) smallR73) smallR74) smallR75) smallR76) smallR77) smallR78) smallR79) smallR80) smallR81) smallR82) smallR83) smallR84) smallR85) smallR86) smallR87) smallR88) smallR89) smallR90) smallR91) smallR92) smallR93) smallR94) smallR95) smallR96) smallR97) smallR98) smallR99) smallR100) smallR101) smallR102) smallR103) smallR104) smallR105) smallR106) smallR107) smallR108) smallR109) smallR110) smallR111) smallR112) smallR113) smallR114) smallR115) smallR116) smallR117) smallR118) smallR119) smallR120) smallR121) smallR122) smallR123) smallR124) smallR125) smallR126) smallR127) smallR128) smallR129) smallR130) smallR131) smallR132) smallR133)
  have he := (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    smallE0 smallE1) smallE2) smallE3) smallE4) smallE5) smallE6) smallE7) smallE8) smallE9) smallE10) smallE11) smallE12) smallE13) smallE14) smallE15) smallE16) smallE17) smallE18) smallE19) smallE20) smallE21) smallE22) smallE23) smallE24) smallE25) smallE26) smallE27) smallE28) smallE29) smallE30) smallE31) smallE32) smallE33) smallE34) smallE35) smallE36) smallE37) smallE38) smallE39) smallE40) smallE41) smallE42) smallE43) smallE44) smallE45) smallE46) smallE47) smallE48) smallE49) smallE50) smallE51) smallE52) smallE53) smallE54) smallE55) smallE56) smallE57) smallE58) smallE59) smallE60) smallE61) smallE62) smallE63) smallE64) smallE65) smallE66)
  have hb := closeLedger (d := small) hr he (by decide +kernel)
  unfold rows ledger
  exact hb

theorem small_edges : w.edges.all edgeOK = true := by
  unfold w lookup size
  exact smallLedger.1

theorem small_budget : budgetOK small rows lookup size = true := by
  unfold lookup size
  exact smallLedger.2

end

section
open Giuga.Graph.High

open Giuga.Strengthened.Blocks

private theorem highLedger : ledgerFacts high rows ledger := by
  have hr := (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    (together
    highR0 highR1) highR2) highR3) highR4) highR5) highR6) highR7) highR8) highR9) highR10) highR11) highR12) highR13) highR14) highR15) highR16) highR17) highR18) highR19) highR20) highR21) highR22) highR23) highR24) highR25) highR26) highR27) highR28) highR29) highR30) highR31) highR32) highR33) highR34) highR35) highR36) highR37) highR38) highR39) highR40) highR41) highR42) highR43) highR44) highR45) highR46) highR47) highR48) highR49) highR50) highR51) highR52) highR53) highR54) highR55) highR56) highR57) highR58) highR59) highR60) highR61) highR62) highR63) highR64) highR65) highR66) highR67) highR68) highR69) highR70) highR71) highR72) highR73) highR74) highR75) highR76) highR77) highR78) highR79) highR80) highR81) highR82) highR83) highR84) highR85) highR86) highR87) highR88) highR89) highR90) highR91) highR92) highR93) highR94) highR95) highR96) highR97) highR98) highR99) highR100) highR101) highR102) highR103) highR104) highR105) highR106) highR107) highR108) highR109) highR110) highR111) highR112) highR113) highR114) highR115) highR116) highR117) highR118) highR119) highR120) highR121) highR122) highR123) highR124) highR125) highR126) highR127) highR128) highR129) highR130) highR131) highR132) highR133)
  have he := (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    (edgesTogether
    highE0 highE1) highE2) highE3) highE4) highE5) highE6) highE7) highE8) highE9) highE10) highE11) highE12) highE13) highE14) highE15) highE16) highE17) highE18) highE19) highE20) highE21) highE22) highE23) highE24) highE25) highE26) highE27) highE28) highE29) highE30) highE31) highE32) highE33) highE34) highE35) highE36) highE37) highE38) highE39) highE40) highE41) highE42) highE43) highE44) highE45) highE46) highE47) highE48) highE49) highE50) highE51) highE52) highE53) highE54) highE55) highE56) highE57) highE58) highE59) highE60) highE61) highE62) highE63) highE64) highE65) highE66) highE67) highE68) highE69)
  have hb := closeLedger (d := high) hr he (by decide +kernel)
  unfold rows ledger
  exact hb

theorem high_edges : w.edges.all edgeOK = true := by
  unfold w lookup size
  exact highLedger.1

theorem high_budget : budgetOK high rows lookup size = true := by
  unfold lookup size
  exact highLedger.2

end

end Giuga.Strengthened

#print axioms Giuga.Strengthened.small_edges
#print axioms Giuga.Strengthened.high_edges
#print axioms Giuga.Strengthened.small_budget
#print axioms Giuga.Strengthened.high_budget
