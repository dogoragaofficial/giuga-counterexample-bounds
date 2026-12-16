import SecondCount
import SecondPrime
import SecondStatement
import SecondWindow

/-!
A second derivation from the power-sum hypothesis, sharing foundational
lemmas and certificate data with the first. The first statement has the same
binders and conclusion as the one in Bounds.lean. A second version uses
the residue ring and the maximum of the finite set of prime divisors.
-/

namespace Giuga.Second

/-- Two necessary conditions. No digit cutoff or divisibility by 146965
is required. -/
theorem counterexample_bounds {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    8146 ≤ n.primeFactors.card ∧
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p := by
  have candidate : IsGiugaCounterexample n := ⟨hn, hc, hs⟩
  exact ⟨count candidate, prime candidate⟩

/-- Equivalent formulation with the literal residue −1 in ZMod n. -/
theorem classical_bounds {n : ℕ} (h : ClassicalCase n) :
    8146 ≤ n.primeFactors.card ∧ MaxBound n := by
  have candidate := (classical_iff n).mp h
  have hn := candidate.1
  exact ⟨count candidate, (max_iff n (by omega)).mpr (prime candidate)⟩

/-- The non-core branch of the second prime proof gives an additional
restriction even when no upper limit is placed on the largest prime. -/
theorem many_large_factors {n : ℕ} (h : IsGiugaCounterexample n)
    (missing : ¬ (5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n)) :
    434 ≤ (n.primeFactors.toList.filter (fun p => decide (740000 < p))).length := by
  obtain ⟨factors, excess⟩ := primeInputs h
  rcases coreOrMany factors excess with core | many
  · obtain ⟨a, b, c⟩ := core
    exact (missing ⟨(factors.divisors 5 a).2, (factors.divisors 7 b).2,
      (factors.divisors 13 c).2⟩).elim
  · exact many

/-- If one of the three small primes is missing, the 434 distinct
large factors cannot all fit below 746231. -/
theorem noncore_prime {n : ℕ} (h : IsGiugaCounterexample n)
    (missing : ¬ (5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n)) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 746231 ≤ p := by
  obtain ⟨factors, _⟩ := primeInputs h
  obtain ⟨p, hp, hb⟩ := wideWindow factors (many_large_factors h missing)
  have hm := Finset.mem_toList.mp hp
  exact ⟨p, Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm, hb⟩

end Giuga.Second

#print Giuga.Second.counterexample_bounds
#print axioms Giuga.Second.counterexample_bounds
#print axioms Giuga.Second.classical_bounds
#print axioms Giuga.Second.many_large_factors
#print axioms Giuga.Second.noncore_prime

#print axioms Giuga.Second.noRoot0
#print axioms Giuga.Second.noRoot1
