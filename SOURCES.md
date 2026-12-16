# Sources, data and scope of review

The question is [Giuga’s conjecture on primality, OPG-37411](https://www.unsolvedmath.com/problems/OPG-37411). All results in this repository concern a hypothetical **composite** solution with $n>1$.

## Earlier work used here

- [Borwein, Borwein, Borwein and Girgensohn, *Giuga’s Conjecture on Primality* (1996)](https://doi.org/10.1080/00029890.1996.12004697). Theorems 1 and 3 give the local conditions and the two-prime factorization. [Authors’ copy](https://www.cecm.sfu.ca/~pborwein/PAPERS/P114.pdf).
- [Borwein, Maitland and Skerritt, *Computation of an Improved Lower Bound to Giuga’s Primality Conjecture* (2013)](https://math.colgate.edu/~integers/n67/n67.pdf). See the treatment of compatible prime sets and Theorem 12.
- [Tyler B. Hughes, *How Many Prime Factors Could a Counterexample to Giuga’s Conjecture Have?*, edition 7](https://mathdiscoveries.org/results/giuga). The 8,138-factor lower bound, greedy reference set, relaxed examples and calculations provide the starting point for our count comparison. The [pinned code](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/blob/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLeanCertL5.lean) supplies the comparison prices.
- [*Size and counting bounds for Giuga–Agoh counterexamples*, Hexagon, 2 December 2026](https://hexagonmath.org/pdf/2612.00263v1#page=4). Lemmas 3.2 and 4.1 and §4 are precedents for bounding changes to a reference set and using Euclidean reconstruction.
- [José María Grau and Raúl Sánchez Galán, *Size and counting bounds for Giuga’s primality conjecture*, arXiv:2612.08266v1](https://arxiv.org/abs/2612.08266v1). See [Theorems 2–4](https://arxiv.org/pdf/2612.08266v1#page=2), [§S3.3](https://arxiv.org/pdf/2612.08266v1#page=20) and [§§S6.1–S6.2](https://arxiv.org/pdf/2612.08266v1#page=28). The continued-fraction recurrence, auxiliary polynomials and related restrictions have direct precedents in this work.

## Third-party data

José María Grau Ribas and Raúl Sánchez Galán released [their computational certificate archive, version 1.0.0](https://doi.org/10.5281/zenodo.24840798), under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The following files from `Giuga_MathComp/supplement/digits/` in their `Giuga.zip` are embedded **unchanged** in [verify_740000.py](round-1/Giuga-740000/verify_740000.py).

- `polynomial_00.hex`
- `rules_00.txt`
- `size_rebalanced_01.hex`
- `rules_01.txt`

The three congruence designs (`small.json`, `full.json`, `high.json`) are separate inputs generated for this investigation. The [high/512 example](priority-check/high-512.json) extracts one system from the high design. The license above applies to the identified third-party files. No blanket license is asserted for the rest of the repository.

## What was checked

The two folders preserve the original research and comparison packets. AI agents generated the arguments, code, transcripts and internal audit notes. Internal review included separate implementations for several steps. Both full quadratic parameter scans used the same C# implementation. The separate Python analysis checked selected cases and bounds.

The team has not obtained external peer review or a proof-assistant verification of the proposed extensions. The comparison with earlier work covers the specified tests and revisions. It cannot establish that no one else has proved these bounds or that all alternative uses of the earlier methods fail. The [detailed comparison](priority-check/README.md) sets out those limits.
