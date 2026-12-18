# Sources, data and scope of review

The question is [Giuga’s conjecture on primality, OPG-37411](https://www.unsolvedmath.com/problems/OPG-37411). All results in this repository concern a hypothetical **composite** solution with $n>1$.

## Earlier work used here

- [Borwein, Borwein, Borwein and Girgensohn, *Giuga’s Conjecture on Primality* (1996)](https://doi.org/10.1080/00029890.1996.12004697). Theorems 1 and 3 give the local conditions and the two-prime factorization. [PDF at Stony Brook](https://www.math.stonybrook.edu/~moira/mat331-spr10/papers/1996%20BorweinGiuga%27s%20Conjecture%20on%20Primality.pdf).
- [Borwein, Maitland and Skerritt, *Computation of an Improved Lower Bound to Giuga’s Primality Conjecture* (2013)](https://math.colgate.edu/~integers/n67/n67.pdf). See the treatment of compatible prime sets and Theorem 12.
- [Tyler B. Hughes, *How Many Prime Factors Could a Counterexample to Giuga’s Conjecture Have?*, edition 7](https://mathdiscoveries.org/results/giuga). The 8,138-factor lower bound, greedy reference set, relaxed examples and calculations provide the starting point for our count comparison. The [pinned code](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/blob/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLeanCertL5.lean) supplies the comparison prices.
- [*Size and counting bounds for Giuga–Agoh counterexamples, after Borwein, Hughes, Luca, Pomerance and Shparlinski*, manuscript dated 2 December 2026](https://hexagonmath.org/pdf/2612.00263v1#page=4). The [Hexagon record](https://hexagonmath.org/2612.00263v1) lists Floris Alderliefste as contributor and submitter on 3 December. Theorem 1.1 reports $n>10^{43750}$ and $P>475000$. The Hexagon label identifies the platform. Lemmas 3.2 and 4.1 and §4 are precedents for bounding changes to a reference set and using Euclidean reconstruction.
- [José María Grau and Raúl Sánchez Galán, *Size and counting bounds for Giuga’s primality conjecture*, arXiv:2612.08266v1](https://arxiv.org/abs/2612.08266v1). See [Theorems 2–4](https://arxiv.org/pdf/2612.08266v1#page=2), [§S3.3](https://arxiv.org/pdf/2612.08266v1#page=20) and [§§S6.1–S6.2](https://arxiv.org/pdf/2612.08266v1#page=28). The continued-fraction recurrence, auxiliary polynomials and related restrictions have direct precedents in this work.

## Third-party data

José María Grau Ribas and Raúl Sánchez Galán released [their computational certificate archive, version 1.0.0](https://doi.org/10.5281/zenodo.24840798), under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The following files from `Giuga_MathComp/supplement/digits/` in their `Giuga.zip` are embedded **unchanged** in [verify_740000.py](round-1/Giuga-740000/verify_740000.py).

- `polynomial_00.hex`
- `rules_00.txt`
- `size_rebalanced_01.hex`
- `rules_01.txt`

The three congruence designs (`small.json`, `full.json`, `high.json`) are separate inputs generated for this investigation. The [high/512 example](priority-check/high-512.json) extracts one system from the high design. The license above applies to the identified third-party files. No blanket license is asserted for the rest of the repository.

## Lean sources

The [Lean project](GiugaLean/README.md) formalizes the two main bounds on a hypothetical counterexample from [the original research revision](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882). Its [manifest](GiugaLean/SHA256SUMS) covers the current source files, generators, dependency pins, license, documentation and verification log.

The project includes Tyler B. Hughes’s [Giuga.lean](GiugaLean/Giuga.lean) and [Giuga modules](GiugaLean/Giuga/) under the [Apache 2.0 license](GiugaLean/LICENSE). [Prefix.lean](GiugaLean/Prefix.lean) identifies its changes to Hughes’s work. The [project credits](GiugaLean/README.md#sources-and-attribution) describe the conversion of the four CC BY 4.0 data files above into Lean structures with additional witnesses.

## Testing the data across formats

The [upstream check](tools/check_sources.py) compares the four original files with the embedded ZIP, and Hughes’s 13 source files and license with his pinned source archive. [License details and links](LICENSES.md) identify the exact inputs and changes. The separate [table check](tools/check_tables.py) parses the bundled files and the packed Lean representations. It compares 22 coefficients and 49,230 retained rules. For the cutoff 740,000 the conversion disables inapplicable triggers, removes empty rules and clears unused fields before packing.

[Rule validation](GiugaLean/TableTests.lean#L191-L201) checks the required divisibilities and coprimality. [SecondRoots](GiugaLean/SecondRoots.lean#L131-L139) proves that the two polynomials cannot vanish, using kernel evaluation. The [generic polynomial proof](GiugaLean/Polynomial.lean#L299-L312) turns those properties and height estimates into the required bound. Neither route assumes that the upstream authors’ numerical conclusion is true. Both share specifications and certificate inputs.

## What was checked

The [first revision](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882) preserves the original research and comparison packets. The current text incorporates corrections and links to the subsequent Lean proofs. AI agents generated the arguments, code, transcripts and internal audit notes. Internal review included separate implementations for several steps. Both full quadratic parameter scans used the same C# implementation. The earlier Python analysis checked selected cases and bounds. A [new independent replay](NUMERICAL-REPLAY.md) covers the entire quotient range using fixed stars.

The [first Lean axiom reports](GiugaLean/verification.txt#L132-L159) list only standard axioms for the factor count and 24 additional compiled computations for the largest prime. The [second proof](GiugaLean/SECOND-PROOF.md) uses the same reference data, the graph and polynomial inputs above and some of the first development’s lemmas. It replaces two prime-list comparisons and two polynomial scans. The [comparison transcript](GiugaLean/comparison.txt) identifies the 20 remaining compiled checks and records the additional conditional result for a missing divisor among 5, 7 and 13.

The [previous revision](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/89c57548a7c5a3ec75e24a622714756778fa186d/GiugaLean) preserves the first implementation. In this revision, `GraphChecks.lean` accepts the prime-list equality as an explicit input and `LargestPrime.lean` supplies its previous proof. The first combined theorem retains its original statement and axiom list. The [formal Appendix A](GiugaLean/APPENDIX-A.md) treats the two size refinements. The [formal Appendix C](GiugaLean/APPENDIX-C.md) treats the interval count and upper bound. No external referee report is included. The [comparison with earlier work](priority-check/README.md) covers the specified tests and revisions and does not establish priority.

The [16 December revision](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/0508c6c5f0caa5c6a9423ce2a6520754cf1da437) retained two compiled checks for the mixed congruence systems. The [kernel proofs](GiugaLean/KernelSystemsProof.lean) now establish both statements from the original rows. The [assumption reports for the main results](GiugaLean/supplement-audit.txt) show only the standard axioms for the strengthened bounds. The [combined theorem](GiugaLean/final-audit.txt) also includes the conditional cubic inequality, which still uses the finite scan in Appendix C.2. The original source data and their attribution are unchanged.
