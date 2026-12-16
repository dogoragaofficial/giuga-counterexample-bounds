import SecondPrimeLocal
import SecondPrimeStars
import SecondPrimeGraph
import StrengthenedGraph
import KernelPairs
import SecondCount
import SecondStatement
import SecondRoots
import KernelPoly
import KernelExtra

/-!
Strengthened replay of the argument in SecondPrime.lean. Under the contrary assumption at most
six factors can lie above 740000. Their product fits in 117 bits, and
the resulting charge estimate forces at least ten such factors.
-/
namespace Giuga.Strengthened
open Product Giuga.Second

set_option exponentiation.threshold 65536

private theorem polynomialPayments {n : Nat} {w : Weights} {d : Design}
    (h₀ : ∀ p ∈ w.pool, w.g₀ p ≤ Polynomial.credit Heights.ws0 p)
    (h₁ : ∀ p ∈ w.pool, w.g₁ p ≤ Polynomial.credit Heights.ws1 p)
    (regime : (n ≤ 10^65319 ∧ d.degree = 0) ∨ (10^65319 ≤ n ∧ 11 ≤ d.degree+1))
    (xs : List Nat) (loc : Polynomial.Local xs n) (cov : ∀ p ∈ xs, p ∈ w.pool) :
    2 ^ total xs w.g₀ ≤ 2 ^ d.h₀ * (n^D)^d.degree ∧
    2 ^ total xs w.g₁ ≤ 2 ^ d.h₁ * (n^D)^d.degree := by
  constructor
  · have cmp := total_le (fun p hp => h₀ p (cov p hp))
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) cmp)
    exact Polynomial.polynomial (d := d.degree) loc Strengthened.tests0 Strengthened.coprime0
      (by decide : 0 < (61 : Nat)^11) noRoot0 Heights.lower Heights.mass0
      (by rw [Heights.length0]; exact regime)
  · have cmp := total_le (fun p hp => h₁ p (cov p hp))
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) cmp)
    exact Polynomial.polynomial (d := d.degree) loc Strengthened.tests1 Strengthened.coprime1
      (by decide : 0 < (127 : Nat)^11) noRoot1 Heights.lower Heights.mass1
      (by rw [Heights.length1]; exact regime)

/-- Keep the design abstract while combining the exponential inequalities.
Their exponents are logarithmic weights and can be larger than 2^32. -/
private theorem forDesign {n : Nat} {ps : List Nat} {w : Weights} {d : Design}
    (h : Local.Factors n ps) (hr : n < total ps (fun p => n/p))
    (hc : Interval.Core ps) (ht : (tail ps).prod < 2 ^ 117)
    (hg : Graph.Checked d w) (hf : ∃ rows as lg, Average.Tables d w rows as lg)
    (h₀ : ∀ p ∈ w.pool, w.g₀ p ≤ Polynomial.credit Heights.ws0 p)
    (h₁ : ∀ p ∈ w.pool, w.g₁ p ≤ Polynomial.credit Heights.ws1 p)
    (regime : (n ≤ 10^65319 ∧ d.degree = 0) ∨ (10^65319 ≤ n ∧ 11 ≤ d.degree+1))
    (budget : 740000 * (d.numerator + 2 * d.coeff * (117 * D)) ≤ 739991 * (2 * unit)) :
    9 < (tail ps).length :=
  corePressure h hr hc ht hg hf
    (polynomialPayments (w := w) (d := d) h₀ h₁ regime) budget

private theorem tenRequired {n : Nat} {ps : List Nat}
    (h : Local.Factors n ps) (hr : n < total ps (fun p => n/p))
    (hc : Interval.Core ps) (ht : (tail ps).prod < 2 ^ 117) :
    9 < (tail ps).length := by
  rcases Nat.le_total n (10^65319) with lo | hi
  · exact forDesign h hr hc ht Strengthened.smallChecked Strengthened.smallFunding
      Poly.small₀ Poly.small₁ (.inl ⟨lo, rfl⟩) (by decide +kernel)
  · exact forDesign h hr hc ht Strengthened.highChecked Strengthened.highFunding
      Poly.high₀ Poly.high₁ (.inr ⟨hi, by decide⟩) (by decide +kernel)

/-- Every counterexample has a prime divisor at least 740189. -/
theorem prime {n : ℕ} (h : IsGiugaCounterexample n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p := by
  obtain ⟨factors, excess⟩ := primeInputs h
  apply Classical.byContradiction
  intro absent
  have below : ∀ p ∈ n.primeFactors.toList, p < 740189 := by
    intro p hp
    have hm := Finset.mem_toList.mp hp
    exact Nat.lt_of_not_ge fun hge =>
      absent ⟨p, Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm, hge⟩
  have window := inWindow factors below
  have core := forceCore factors excess window
  obtain ⟨atMostSix, bits⟩ := screen factors window core
  have atLeastTen := tenRequired factors excess core bits
  omega

/-- Two necessary conditions. No digit cutoff or divisibility by 146965
is required. -/
theorem counterexample_bounds {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    8146 ≤ n.primeFactors.card ∧
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p := by
  have candidate : IsGiugaCounterexample n := ⟨hn, hc, hs⟩
  exact ⟨count candidate, Strengthened.prime candidate⟩

/-- Equivalent formulation with the literal residue −1 in ZMod n. -/
theorem classical_bounds {n : ℕ} (h : ClassicalCase n) :
    8146 ≤ n.primeFactors.card ∧ MaxBound n := by
  have candidate := (classical_iff n).mp h
  have hn := candidate.1
  exact ⟨count candidate, (max_iff n (by omega)).mpr (Strengthened.prime candidate)⟩

end Giuga.Strengthened

#print axioms Giuga.Strengthened.prime
#print axioms Giuga.Strengthened.counterexample_bounds
#print axioms Giuga.Strengthened.classical_bounds
