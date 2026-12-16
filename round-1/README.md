# Giuga’s conjecture | First research round

**16 December 2026.** Start with [the four-page report](Giuga-report.pdf). Its editable source is [Giuga-report.typ](Giuga-report.typ). The target is [OPG-37411](https://www.unsolvedmath.com/problems/OPG-37411).

This packet gives necessary conditions on a hypothetical composite solution. The [original release](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882/round-1) predates the [Lean formalization](../GiugaLean/README.md) of the 8,146 and 740,189 bounds. The additional conditional estimates rely on the mathematical arguments and computations below. The conjecture remains open. We make no claim of external acceptance or priority.

## Reading guide

| Question | Proof and certificate | Independent checks and refinements |
|---|---|---|
| Why at least 8,146 distinct prime factors? Why at least 8,274 if the number is at most $10^{66501}$? | [Factor count and size](Giuga-8146/Proof.md), especially §§3 and 4.1 | [Independent reconstruction](Giuga-8146-audit/Audit.md) |
| Why must a prime factor be at least 740,189? | [Product inequalities](Giuga-740000/PROOF.md) | [Sharper product bounds and the open interval above 740,000](Giuga-740000-audit/review740.md) |
| What does the two-prime factorization imply for multiples of 146,965 below $10^{235699}$? | [Quadratic conditions](GiugaQuadratic/GiugaSquareClasses.md) | [Independent checks, exact size ceiling and 1,587-factor statement](GiugaQuadratic-audit/review_quadratic.md) |

The technical notes preserve the original claims and the refinements separately. The report incorporates the sharper, independently checked versions. In particular, the original quadratic scan uses a conservative bit ceiling and gets 1,584 interval primes. The separate interval check uses the exact bit length and gets 1,587. The latter does not require extending either parameter scan.

Within the specified five-prime case, the existence of a suitable list of 1,587 primes needs no numerical preprint result. The assertion for every choice of up to 1,587 primes uses the lower size bound reported in [Grau and Sánchez Galán, Theorem 2](https://arxiv.org/pdf/2612.08266v1). Their Theorem 3 forces the five primes only through $1.3 \times 10^{235698}$. The proof here explicitly assumes divisibility by 146,965 in the larger window.

## One-command reproduction

The complete replay was tested on Windows with Python 3.11, gmpy2 2.3.2 and the 64-bit .NET Framework 4.x C# compiler. Extract the whole directory and keep the relative paths. From the directory containing this file, in an environment with these requirements already available, run

    python -B check.py

Alternatively, with uv and access to the named dependency, run

    uv run --no-project --python 3.11 --with gmpy2==2.3.2 python -B check.py

Do not disable assertions. The checks themselves make no network calls. The complete replay checks saved outputs, runs the two independent prime-product scripts in order, compiles the original C# source in a temporary directory with overflow checking, and runs both complete parameter scans. The wrapper enforces the full limits, exactly 1,584 for the original interval calculation, zero unresolved cases, and agreement with all eight output lines. It leaves the original reviewed source unchanged. The separate Python cross-check verifies 1,587 with the sharper bit ceiling.

The checks establish finite inequalities and the absence of exceptions in the specified scans. The accompanying mathematical proofs explain why these facts apply to arbitrarily large candidate integers. A successful run by itself is not a proof of the conjecture.

## Individual checks

Run each command from the folder in the first column. Use Python 3.11 with assertions enabled.

| Directory | Command | Expected output |
|---|---|---|
| Giuga-8146 | `python -B verify_refinements.py` | expected_refinements.txt, including both earlier stages |
| Giuga-8146-audit | `python -B audit_8146.py` | audit_output.txt |
| Giuga-740000 | `python -B verify_740000.py` | expected.txt |
| Giuga-740000-audit | `python -B audit740_crt.py ../Giuga-740000` | crt_checks.txt |
| Giuga-740000-audit | `python -B audit740_bounds.py ../Giuga-740000` | bounds_checks.txt |
| GiugaQuadratic | `python -B run_checked.py` | output.txt followed by a success message |
| GiugaQuadratic-audit | `python -B quadratic_check.py` | independent_output.txt |

Only the two independent prime-product scripts require gmpy2. It also speeds up the main prime-product verifier. The C# wrapper uses the Windows compiler. For manual compilation see the final section of GiugaSquareClasses.md. The other Python scripts use the standard library. The separate quadratic checker rebuilds the candidate counts and the two closest stopping cases. The full graph scans use the C# source.

## Sources and data

- [Borwein, Borwein, Borwein and Girgensohn (1996)](https://doi.org/10.1080/00029890.1996.12004697), published. See [the Stony Brook copy](https://www.math.stonybrook.edu/~moira/mat331-spr10/papers/1996%20BorweinGiuga%27s%20Conjecture%20on%20Primality.pdf), Theorems 1 and 3.
- [Borwein, Maitland and Skerritt (2013)](https://math.colgate.edu/~integers/n67/n67.pdf), published. See Theorem 12 and the discussion of the greedy prime set.
- [Hughes, edition 7](https://mathdiscoveries.org/static/papers/giuga/2026-12-07-v7/giuga-2026-12-07-v7-paper.pdf), unrefereed. See Theorems 2–4 and Lemma 11.
- [Grau and Sánchez Galán, 4 December 2026](https://arxiv.org/abs/2612.08266v1), preprint. See Theorems 2–4 and supplementary §§S6.1–S6.2.
- [Grau Ribas and Sánchez Galán, certificate archive](https://doi.org/10.5281/zenodo.24840798), version 1.0.0, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The four files polynomial_00.hex, rules_00.txt, size_rebalanced_01.hex and rules_01.txt are embedded unchanged in verify_740000.py. Its other three embedded data files are the congruence designs for this calculation. The mathematical properties used from the archive are checked locally.

SHA256SUMS.txt lists the SHA-256 digest of every other file in this directory. The report source uses Typst with Cambria and Calibri. No PDF-building software is needed to read the report or run the mathematics.
