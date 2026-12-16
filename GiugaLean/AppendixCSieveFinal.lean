import AppendixCSieve
import AppendixCSieveData
import AppendixCScan

/-!
Appendix C.1, from the original hypotheses. The analytic implication,
the coverage check, and the complete star packing use kernel proofs.
The proof uses Sieve.solo_bound. Only Sieve.scanned needs compiled evaluation.
-/
namespace Giuga.AppendixC

set_option exponentiation.threshold 1000000

/-- All positive j up to and including one billion fail for every
exceptional prime p > 10^9. -/
theorem power_sum_excludesSmall {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10^235699) : ExcludesSmall n :=
  Sieve.excludesSmall h hd hu Sieve.Packing.covered Sieve.Packing.certified
    (fun _ hj huj hcore => Sieve.solo_bound hj huj hcore)

/-- Strict integer form of the upper bound in Appendix C.1. -/
theorem power_sum_cube {n : ℕ} (h : IsGiugaCounterexample n)
    (hd : 146965 ∣ n) (hu : n < 10^235699) :
    ∀ p ∈ n.primeFactors, 10^9 * p^3 < n :=
  cube_of_exclusion h hd hu (power_sum_excludesSmall h hd hu)

end Giuga.AppendixC

#print axioms Giuga.AppendixC.power_sum_excludesSmall
#print axioms Giuga.AppendixC.power_sum_cube
