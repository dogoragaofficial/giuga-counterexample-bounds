# Two bounds for a possible counterexample to Giuga's conjecture

The [first proof](Bounds.lean) and [second proof](SecondBounds.lean) formalize the two unconditional bounds in the [research repository at c380a2b](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882). Both are AI-assisted. See the [side-by-side guide](SECOND-PROOF.md) for shared inputs, new arguments and a conditional result when 5, 7 or 13 is missing. The [first run](verification.txt) and [comparison](comparison.txt) record Lean's output.

For every natural number n at least 2 that is composite and satisfies the power-sum congruence, both restrictions hold. The interval Ico 1 n contains precisely 1 through n − 1. The residue n − 1 represents −1 modulo n.

```lean
theorem Giuga.counterexample_bounds {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n)
    (hs : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :
    8146 ≤ n.primeFactors.card ∧
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p
```

The finite set of prime factors counts each prime once. The existential statement implies that the largest prime divisor is at least 740,189. There is no upper bound on n and no assumption about divisibility by 146,965. These are necessary conditions. The existence of a composite solution remains open.

## Recheck from source

Use a 64-bit machine with Lean installed through elan, Git and Python 3.10 or later. Run the following from the `GiugaLean` directory in this checkout. The first command needs network access to obtain the pinned dependencies and mathlib build cache. Keep the included lockfile.

```sh
lake exe cache get
lake env python3 -B compare_proofs.py --jobs 2
```

The comparison script builds both developments from source in a temporary directory. It checks theorem types, the imports of the second proof in isolation, and the complete axiom sets. Each Lean process uses a single worker and a larger stack for integer computations. If memory is limited, use `--jobs 1`. The following commands check individual entry points separately.

```sh
lake env python3 verify.py --target FactorCount
lake env python3 verify.py --target LargestPrime
lake env python3 verify.py --target SecondCount
lake env python3 verify.py --target SecondPrime
```

The first recorded run used Linux x86-64, Lean 4.35.0, mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`, and `python3 verify.py --jobs 3`. Only the dependencies were prebuilt. The [original project snapshot](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/tree/46e6a301675de1809bfd3f5a69fb1defb255fd18/GiugaLean) preserves that package.

The [local comparison](comparison.txt) used Windows x86-64 with the same Lean and mathlib versions. It compiled all 79 project modules in incremental batches and ran the isolation test in a separate Lean process. The clean replay command above builds in a fresh directory. The archive contains no project build objects. The optional generators below are unnecessary for verification.

## How to read the trust report

The last two commands in [Bounds.lean](Bounds.lean) print the axioms used by each proof, including those inherited from other theorems. The [first GitHub build](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/actions/runs/49842883119) reproduced both lists.

| Theorem | What Lean reports |
| --- | --- |
| [Giuga.power_sum_8146](FactorCount.lean) | Only propext, Classical.choice and Quot.sound. The kernel checks the arithmetic used in this proof. |
| [Giuga.power_sum_740189](LargestPrime.lean) | The same three plus 24 results from native_decide. These computations also rely on Lean's compiler and runtime. |
| [Giuga.Second.count](SecondCount.lean) | The same three standard axioms. |
| [Giuga.Second.prime](SecondPrime.lean) | The three standard axioms and 20 compiled checks. |
| [Giuga.Second.many_large_factors and Giuga.Second.noncore_prime](SecondBounds.lean) | The three standard axioms. Both require at least one of 5, 7 or 13 to be missing. |

Each combined theorem inherits the corresponding largest-prime proof's trust requirements. The first uses compiled checks for mixed congruence systems (2), allocation and credits (6), graphs and pool equality (8), polynomial credits (2), and polynomial tests, coprimality and absence of roots (6). The second replaces both pool equalities and both root scans with [kernel-checked arguments](SECOND-PROOF.md#what-the-proof-checker-trusts). Neither combined theorem depends on `sorryAx`. Removing all compiled checks from the 740,189 proof remains open.

## Guide to the formal arguments

These files give proofs of the two conclusions. Several intermediate arguments differ from the research notes. The supplementary conditional estimates, historical priority and peer review are outside this verification.

- [FromPowerSum.lean](FromPowerSum.lean) uses Tyler B. Hughes's formalization to derive local divisibility, compatibility of prime factors, the exact reciprocal identity and the residue constraint used for counting.
- [Prefix.lean](Prefix.lean) eliminates four branches in the case of fewer than 8,146 prime factors. The remaining set must contain 5, 7 and 13.
- [Count.lean](Count.lean), [Critical.lean](Critical.lean) and [Allocation.lean](Allocation.lean) reduce the remaining possibility to 8,138 factors. For 0, 1, 2 or 3 primes above 100,000,000 the respective omission limits from the 8,135-prime reference set are 224, 189, 149 and 69.
- [Decompose.lean](Decompose.lean) and [Recurrence.lean](Recurrence.lean) exclude those four cases. [Euclid.lean](Euclid.lean), [CheckEuclid.lean](CheckEuclid.lean) and [ReferenceCF.lean](ReferenceCF.lean) prove the required approximation bound by Euclidean division. Lean verifies the steps between the supplied checkpoints.
- [PrimeBridge.lean](PrimeBridge.lean) combines the mixed congruence systems, polynomial bounds and graph certificates at the 740,000 cutoff. It covers both sides of the split at $10^{65319}$. When 5, 7 and 13 all divide n, [LargestPrime.lean](LargestPrime.lean) proves that the product of prime factors above 740,000 exceeds $10^{41}$.
- [Interval.lean](Interval.lean) shows that at most six compatible primes in that interval could occur if every prime divisor were below 740,189. Their product is too small. For the other choices of small primes, [Other.lean](Other.lean) uses six groups of graph certificates and the sufficient upper bound 0.9995 for the reciprocal contribution through 740,000. Even all 14 primes in the remaining open interval would leave the sum below 1.

## Optional data reproduction

Use a separate copy of the repository because several scripts overwrite generated Lean files. The last five generators use the bundled [verify_740000.py](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/blob/c380a2bc2a2217d52f0a9882e7815290a34e5882/round-1/Giuga-740000/verify_740000.py). Run these commands in Bash from `GiugaLean`. The graph script checks the SHA-256 digest and executes an instrumented copy of that verifier. Use Python with assertions enabled. The systems generator additionally uses gmpy2 (tested with 2.3.2).

```sh
python3 check_pools.py
python3 generate_other.py
python3 generate_cf.py
V=../round-1/Giuga-740000/verify_740000.py
python3 generate_heights.py "$V"
python3 generate_tables.py "$V"
python3 generate_graph.py "$V"
python3 generate_funding.py "$V"
python3 generate_systems.py "$V"
sha256sum -c SHA256SUMS
```

## Sources and attribution

- [Giuga counterexample bounds](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882) supplies the target statements, mathematical arguments and data for the computations. This package is a separate formalization.
- Tyler B. Hughes, [How Many Prime Factors Could a Counterexample to Giuga's Conjecture Have?](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/tree/a09f71155ebfe10277546ddc91e1b755fe3afd24). Giuga.lean and the included Giuga/ modules are copied unchanged from that revision under the [Apache 2.0 license](LICENSE). Prefix.lean adapts Giuga/MaxLean.lean and identifies its modifications in the header.
- J. M. Grau and R. Sánchez Galán, [Size and counting bounds for Giuga's primality conjecture](https://arxiv.org/abs/2612.08266v1). The polynomial coefficients and rule tables of J. M. Grau Ribas and R. Sánchez Galán, [Lean proofs and computational certificates, v1.0.0](https://doi.org/10.5281/zenodo.24840798), are used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The four files polynomial_00.hex, rules_00.txt, size_rebalanced_01.hex and rules_01.txt embedded in the research verifier have been converted to Lean data structures and augmented with computed witnesses.
