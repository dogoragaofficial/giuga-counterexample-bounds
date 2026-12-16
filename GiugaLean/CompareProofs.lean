import SecondBounds
import Bounds
import Lean.Elab.Command

/-!
Run from GiugaLean with "lake env python3 compare_proofs.py --jobs 2".
The driver also elaborates a separate probe importing only the second proof
and Lean, so the joint imports here cannot hide a dependency on the first proof.
-/

namespace Giuga.ProofComparison

-- Fix the public statement independently of either development. Lean checks
-- both the terms below and the actual declaration types, without pretty printing.
private theorem specification {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    8146 ≤ n.primeFactors.card ∧
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p :=
  Giuga.counterexample_bounds hn hc hs

example {n : ℕ} (h : Giuga.IsGiugaCounterexample n) :
    8146 ≤ n.primeFactors.card := Giuga.Second.count h

example {n : ℕ} (h : Giuga.IsGiugaCounterexample n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p := Giuga.Second.prime h

-- Expr.eqv compares the complete expression up to bound variable names,
-- ignoring binder annotations. Check the public binder modes separately.
private def sameBinders : Lean.Expr → Lean.Expr → Bool
  | .forallE _ _ b i, .forallE _ _ c j => i == j && sameBinders b c
  | .forallE .., _ | _, .forallE .. => false
  | _, _ => true

run_cmd do
  let env ← Lean.getEnv
  let some (.thmInfo spec) := env.find? ``specification
    | throwError "missing comparison specification"
  for name in [`Giuga.counterexample_bounds, `Giuga.Second.counterexample_bounds] do
    let some (.thmInfo decl) := env.find? name
      | throwError "missing theorem {name}"
    unless decl.levelParams.isEmpty && decl.type == spec.type && sameBinders decl.type spec.type do
      throwError "theorem type or binder mismatch for {name}"

end Giuga.ProofComparison

run_cmd Lean.logInfo "GIUGA_COMPARISON_BEGIN"

#print axioms Giuga.power_sum_8146
#print axioms Giuga.power_sum_740189
#print axioms Giuga.counterexample_bounds
#print axioms Giuga.Second.count
#print axioms Giuga.Second.prime
#print axioms Giuga.Second.counterexample_bounds

run_cmd Lean.logInfo "GIUGA_COMPARISON_END"
