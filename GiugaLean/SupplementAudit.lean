import StrengthenedBounds
import AppendixAPrefix
import AppendixCQuotient
import SecondBounds
import Lean.Elab.Command

/-!
Compare theorem *types* with the published statements, then print the
transitive trust sets. No result below is imported by the new proofs.
-/
namespace Giuga.SupplementAudit
set_option exponentiation.threshold 1000000

private theorem intervalSpec {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10^235699) :
    1587 ≤ (n.primeFactors.toList.filter (fun p => 50000 ≤ p ∧ p < 2500000)).length :=
  AppendixC.power_sum_1587 h hd hu

private def sameBinders : Lean.Expr → Lean.Expr → Bool
  | .forallE _ _ b i, .forallE _ _ c j => i == j && sameBinders b c
  | .forallE .., _ | _, .forallE .. => false
  | _, _ => true

run_cmd do
  let env ← Lean.getEnv
  for (left, right) in [(`Giuga.Second.prime, `Giuga.Strengthened.prime),
      (`Giuga.Second.counterexample_bounds, `Giuga.Strengthened.counterexample_bounds),
      (`Giuga.Second.classical_bounds, `Giuga.Strengthened.classical_bounds),
      (`Giuga.Systems.checkedSmall, `Giuga.Systems.Kernel.checkedSmall),
      (`Giuga.Systems.checkedHigh, `Giuga.Systems.Kernel.checkedHigh),
      (``intervalSpec, `Giuga.AppendixC.power_sum_1587)] do
    let some (.thmInfo a) := env.find? left | throwError "missing {left}"
    let some (.thmInfo b) := env.find? right | throwError "missing {right}"
    unless a.levelParams.isEmpty && b.levelParams.isEmpty && a.type == b.type &&
        sameBinders a.type b.type do
      throwError "different theorem types for {left} and {right}"
  Lean.logInfo "GIUGA_SUPPLEMENT_BEGIN"

end Giuga.SupplementAudit

#print axioms Giuga.Second.count
#print axioms Giuga.Second.prime
#print axioms Giuga.Strengthened.prime
#print axioms Giuga.Strengthened.counterexample_bounds
#print axioms Giuga.Strengthened.classical_bounds
#print axioms Giuga.Systems.Kernel.checkedSmall
#print axioms Giuga.Systems.Kernel.checkedHigh
#print axioms Giuga.Strengthened.coprime0
#print axioms Giuga.Strengthened.coprime1
#print axioms Giuga.Strengthened.tests0
#print axioms Giuga.Strengthened.tests1
#print axioms Giuga.Strengthened.small_order
#print axioms Giuga.Strengthened.high_order
#print axioms Giuga.Strengthened.small_alloc
#print axioms Giuga.Strengthened.high_alloc
#print axioms Giuga.Strengthened.smallVertices
#print axioms Giuga.Strengthened.highVertices
#print axioms Giuga.Strengthened.Poly.small₀
#print axioms Giuga.Strengthened.Poly.small₁
#print axioms Giuga.Strengthened.Poly.high₀
#print axioms Giuga.Strengthened.Poly.high₁
#print axioms Giuga.Strengthened.Fund.small_credits
#print axioms Giuga.Strengthened.Fund.high_credits
#print axioms Giuga.Strengthened.small_edges
#print axioms Giuga.Strengthened.high_edges
#print axioms Giuga.Strengthened.small_budget
#print axioms Giuga.Strengthened.high_budget
#print axioms Giuga.AppendixA.initial
#print axioms Giuga.AppendixA.tail_ceiling
#print axioms Giuga.AppendixA.original_budget
#print axioms Giuga.AppendixA.approximation
#print axioms Giuga.AppendixA.crt
#print axioms Giuga.AppendixA.lam_eq
#print axioms Giuga.AppendixA.checked8146
#print axioms Giuga.AppendixA.checked8266
#print axioms Giuga.AppendixA.products8146
#print axioms Giuga.AppendixA.products8266
#print axioms Giuga.AppendixC.power_sum_1587
#print axioms Giuga.AppendixC.quotient
#print axioms Giuga.AppendixC.cube_of_exclusion

run_cmd Lean.logInfo "GIUGA_SUPPLEMENT_END"
