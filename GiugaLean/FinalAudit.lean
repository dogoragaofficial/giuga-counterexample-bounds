import FinalResults
import SupplementAudit
import Lean.Elab.Command

/-! Compare the stated hypotheses with the final declarations. The reference
types make the inclusive and strict inequalities explicit. The proposition
for the cubic estimate contains no separate sieve assumption. -/
namespace Giuga.FinalAudit
set_option exponentiation.threshold 1000000

private theorem eqSpec {n : ℕ} (h : IsGiugaCounterexample n) (k : n.primeFactors.card = 8146) :
    10 ^ 86566 < n ∧ 10 ^ 4762 < n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1) :=
  Final.exact_count h k

private theorem lowSpec {n : ℕ} (h : IsGiugaCounterexample n) (k : n.primeFactors.card ≤ 8273) :
    10 ^ 66501 < n ∧ 10 ^ 332 < n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1) :=
  Final.low_count h k

private theorem sizeSpec {n : ℕ} (h : IsGiugaCounterexample n) (hu : n ≤ 10 ^ 66501) :
    8274 ≤ n.primeFactors.card := Final.count_of_size h hu

private theorem cubeSpec {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10 ^ 235699) :
    ∀ p ∈ n.primeFactors, 10 ^ 9 * p ^ 3 < n :=
  AppendixC.power_sum_cube h hd hu

private theorem bothSpec {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10 ^ 235699) :
    1587 ≤ (n.primeFactors.toList.filter (fun p => 50000 ≤ p ∧ p < 2500000)).length ∧
    10 ^ 9 * (n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1)) ^ 3 < n :=
  Final.conditional h hd hu

private theorem combinedSpec {n : ℕ} (hn : 2 ≤ n) (composite : ¬ Nat.Prime n)
    (test : (∑ a ∈ Finset.Ico 1 n, a ^ (n - 1)) ≡ n - 1 [MOD n]) :
    let K := n.primeFactors.card
    let P := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn)
    8146 ≤ K ∧ 740189 ≤ P ∧
    (¬ (5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n) →
      434 ≤ (n.primeFactors.toList.filter (fun r => decide (740000 < r))).length ∧
      746231 ≤ P) ∧
    (K = 8146 → 10 ^ 86566 < n ∧ 10 ^ 4762 < P) ∧
    (K ≤ 8273 → 10 ^ 66501 < n ∧ 10 ^ 332 < P) ∧
    (n ≤ 10 ^ 66501 → 8274 ≤ K) ∧
    (146965 ∣ n → n < 10 ^ 235699 →
      1587 ≤ (n.primeFactors.toList.filter (fun r => 50000 ≤ r ∧ r < 2500000)).length ∧
      10 ^ 9 * P ^ 3 < n) :=
  Final.all_bounds hn composite test

private def binders : Lean.Expr → Lean.Expr → Bool
  | .forallE _ _ b i, .forallE _ _ c j => i == j && binders b c
  | .forallE .., _ | _, .forallE .. => false
  | _, _ => true

run_cmd do
  let env ← Lean.getEnv
  for (left, right) in [(``eqSpec, `Giuga.Final.exact_count),
      (``lowSpec, `Giuga.Final.low_count), (``sizeSpec, `Giuga.Final.count_of_size),
      (``cubeSpec, `Giuga.AppendixC.power_sum_cube), (``bothSpec, `Giuga.Final.conditional),
      (``combinedSpec, `Giuga.Final.all_bounds)] do
    let some (.thmInfo a) := env.find? left | throwError "missing {left}"
    let some (.thmInfo b) := env.find? right | throwError "missing {right}"
    unless a.levelParams.isEmpty && b.levelParams.isEmpty && a.type == b.type &&
        binders a.type b.type do
      throwError "theorem type mismatch for {right}"

end Giuga.FinalAudit

#check Giuga.Final.all_bounds
run_cmd Lean.logInfo "GIUGA_FINAL_BEGIN"
#print axioms Giuga.AppendixA.Enlarged.cert8146
#print axioms Giuga.AppendixA.Enlarged.cert8266
#print axioms Giuga.AppendixA.enlarged8146
#print axioms Giuga.AppendixA.enlarged8266
#print axioms Giuga.AppendixA.bridge8146
#print axioms Giuga.AppendixA.bridge8273
#print axioms Giuga.Final.exact_count
#print axioms Giuga.Final.low_count
#print axioms Giuga.Final.count_of_size
#print axioms Giuga.Final.missing_core
#print axioms Giuga.AppendixC.Sieve.Packing.certified
#print axioms Giuga.AppendixC.Sieve.Packing.covered
#print axioms Giuga.AppendixC.Sieve.accept_sound
#print axioms Giuga.AppendixC.Sieve.excludesSmall
#print axioms Giuga.AppendixC.Sieve.solo_bound
#print axioms Giuga.AppendixC.power_sum_excludesSmall
#print axioms Giuga.AppendixC.power_sum_cube
#print axioms Giuga.Final.conditional
#print axioms Giuga.Final.all_bounds
run_cmd Lean.logInfo "GIUGA_FINAL_END"
