# Two Lean proofs of the same bounds

Both developments start from a composite natural number $n \ge 2$ satisfying Giuga's power-sum congruence. Both conclude that $n$ has **at least 8,146 distinct prime divisors** and **a prime divisor at least 740,189**. Neither conclusion rules out every composite.

[First theorem](Bounds.lean) · [Second theorem](SecondBounds.lean) · [Statement comparison](CompareProofs.lean) · [Recorded comparison](comparison.txt)

## What changes in the second proof

| Question | First proof | Second proof |
| --- | --- | --- |
| How are 8,138 factors excluded? | Four rank estimates bound missing reference primes separately. | One allocation inequality controls all four cases. |
| How is the final product bounded? | Sort the large additions and update an approximation. | Take one minimum at a time and recompute the gap of the current list. |
| Why must a prime reach 740,189? | The product of factors above 740,000 must exceed $10^{41}$. | Below the proposed cutoff, the same set would have at most six and at least ten members. |
| How many compiled checks does each count proof trust? | 0 | 0 |
| How many does each largest-prime proof trust? | 24 | 20 |

The following files present the deductions in detail.

- [Statement and quantifiers](STATEMENT.md) explains why including zero in the sum and writing $-1$ in the residue ring gives the same hypothesis. [SecondStatement.lean](SecondStatement.lean) also proves that the existential conclusion agrees with a bound on the actual maximum. The nonzero premise is necessary because every prime divides zero.
- [Count argument](COUNT.md) derives $s+115t\le416$, where $s$ counts omitted reference primes and $t$ counts prime factors above $10^8$. The four upper limits on $s$ are 416, 301, 186 and 71. They imply that the reference product is at most $10^{28453}$, in conflict with its verified lower bound $10^{40732}$.
- [Largest-prime argument](PRIME.md) derives the incompatible counts. A sieve leaves only six admissible integers. Their product is below $2^{117}$. Using this sharper product limit in the two weighted estimates forces at least ten factors in the same interval. The split at $10^{65319}$ covers both sides and imposes no size assumption on $n$.

## Additional conditional result

If **any of 5, 7 or 13 fails to divide** a composite solution, it has at least **434 distinct prime factors above 740,000**, and its largest prime factor is at least **746,231**. This statement makes no assumption on the size of $n$.

1. [SecondPrimeStars.lean](SecondPrimeStars.lean) applies six certificates for the possible small factors. The reciprocal estimate forces $740000 < 739567 + |T|$, where $T$ contains the prime factors above 740,000. Thus $|T|\ge434$.
2. [SecondWindow.lean](SecondWindow.lean) considers the 3,115 odd numbers strictly between 740,000 and 746,231. Every prime there is coprime to the product of the odd integers from 3 through 863. Exactly 433 numbers pass this check. Bounding the number of survivors is sufficient, even without proving each survivor prime.
3. [SecondBounds.lean](SecondBounds.lean) combines the lemmas as `many_large_factors` and `noncore_prime`. Both conclusions use the same composite power-sum hypothesis and the missing-divisor condition. When all three primes divide $n$, the general bound remains 740,189.

This conditional result is separate from the size and digit estimates in the [original research packet](../round-1/README.md).

## What the proof checker trusts

The two paths share definitions, number-theoretic lemmas, data and several certificate proofs. The count argument still uses the four prefix certificates, the 8,135-prime reference set, its allocation rows and the Euclidean approximation estimate. The prime argument still uses the six star packings, both graph designs, mixed congruence systems and polynomial coefficients. A defect in a shared input or in the statement deserves attention in both versions.

The second proof eliminates four compiled checks.

- **Two prime-list comparisons.** [SecondGraph.lean](SecondGraph.lean) proves that decoding each graph preserves its prime labels, then joins 134 matching pieces. [GraphChecks.lean](GraphChecks.lean) takes this equality as a proof argument. [LargestPrime.lean](LargestPrime.lean) passes the original compiled equalities to retain the first proof's dependency list.
- **Two polynomial scans.** The first [nonvanishing argument](NoRoots.lean) scans 2,000,081 and 2,000,029 residues. [SecondRoots.lean](SecondRoots.lean) uses $p=61$ and $127$ respectively. Reduce the coefficients modulo $p^{11}$. A root must be $1$ modulo $p$. Substitute $1+pX$ and divide the resulting coefficients by $p^{10}$. The quotient has no root modulo $p$, excluding the original root modulo $p^{11}$. This takes $2(61+127)=376$ residue tests checked by the kernel.

Both count proofs use only `propext`, `Classical.choice` and `Quot.sound`. The second prime proof and combined theorem additionally rely on Lean's compiler and runtime for 20 `native_decide` checks. They cover six graph checks, six funding checks, two mixed systems, two graph-to-polynomial comparisons and four polynomial tests or coprimality checks. The stronger conditional result uses only standard axioms. The number of compiled checks measures dependencies, not probability of error.

## How to verify

From `GiugaLean` in the complete checkout, with Git, elan and Python 3.10 or later installed, run

```sh
sha256sum -c SHA256SUMS
python3 -B check_second.py
lake exe cache get
lake env python3 -B compare_proofs.py --jobs 2
```

[check_second.py](check_second.py) independently recomputes small numerical checks using Python integers, including both polynomial reductions from the archived coefficients. It takes the recorded graph numerators as inputs. [compare_proofs.py](compare_proofs.py) is the formal replay. Choose `--jobs 1` on a machine with limited memory.

- The driver copies the Lean source files to a fresh directory, removes local project build paths from its search path and rebuilds the two developments together. It checks 79 project modules plus a generated isolation test.
- The first theorem imports 64 local modules including itself. The second uses 69, with 55 shared. The isolation test inspects Lean’s environment after importing only `SecondBounds` and Lean's command support. It rejects all nine modules specific to the first proof, the comparison module and the first headline declarations.
- [CompareProofs.lean](CompareProofs.lean) checks both theorem types against the same explicit specification, including binder modes. Bound variable names may differ. The driver compares complete sets of axiom names with the [first verification log](verification.txt) and checks the auxiliary results. Identical counts alone would miss a substituted assumption.
- [Regression tests](test_compare_proofs.py) exercise missing or altered evidence. With `LEAN_TEST_BIN` set to the directory containing the pinned Lean executable, they also run small synthetic examples of changed binders, changed conclusions and prohibited imports. The synthetic examples have no role in the mathematical proof.

The [reference revision](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/tree/89c57548a7c5a3ec75e24a622714756778fa186d/GiugaLean) preserves the previous implementation. These AI-assisted derivations provide a cross-check of the deductions. They do not establish priority, peer review or a solution of Giuga's conjecture.
