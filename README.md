# Giuga’s conjecture · Bounds on a possible counterexample

**Research note · 16 December 2026 · Independent review invited**

[Lean theorem](GiugaLean/Bounds.lean) · [Rebuild the proof](REPRODUCING.md#lean-verification) · [Four-page report (PDF)](round-1/Giuga-report.pdf) · [Proof guide](PROOF-GUIDE.md) · [Comparison with earlier work](priority-check/README.md)

Giuga asked whether a composite integer $n>1$ can satisfy

$$
\sum_{a=1}^{n-1}a^{n-1}\equiv -1\pmod n.
$$

Every prime passes this test. **The conjecture remains open.** This repository gives computer-assisted arguments for two restrictions on any composite that could pass it.

| Quantity | Earlier reported bound | Proposed bound | Where to check |
| :--- | :--- | :--- | :--- |
| Number of distinct prime factors $K$ | [Hughes, ed. 7](https://mathdiscoveries.org/results/giuga) · at least 8,138 | **At least 8,146** | [Argument](round-1/Giuga-8146/Proof.md) · [Internal audit](round-1/Giuga-8146-audit/Audit.md) |
| Largest prime factor $P$ | [Grau and Sánchez Galán, Theorem 4](https://arxiv.org/pdf/2612.08266v1#page=3) · greater than 721,282 | **At least 740,189** | [Product bound](round-1/Giuga-740000/PROOF.md) · [Final step](round-1/Giuga-740000-audit/review740.md) |

Both bounds apply to every composite solution, with no upper limit on $n$ and no requirement that $146965$ divide $n$.

## Lean proof of both bounds

[`Giuga.counterexample_bounds`](GiugaLean/Bounds.lean) starts from the power sum above. It counts distinct prime factors and produces a prime divisor at least 740,189, which gives the same lower bound for the largest prime divisor.

- **[At least 8,146 distinct prime factors](GiugaLean/FactorCount.lean).** Lean reports only its standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- **[A prime divisor of at least 740,189](GiugaLean/LargestPrime.lean).** Lean also reports 24 computations performed by `native_decide`. This proof and the combined theorem rely on Lean’s compiler and runtime in addition to the kernel.

See the [formal proof guide](GiugaLean/README.md), [recorded theorem and axiom lists](GiugaLean/verification.txt#L126-L159) and [GitHub verification runs](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/actions/workflows/lean.yml). The additional conditional estimates below are outside the scope of the combined theorem.

## The step to scrutinize

Hughes exhibits a set of 8,138 primes satisfying seven relaxed conditions. To exclude **every** set of that size, we compare a candidate with a reference set of 8,135 primes. An 8,138-factor candidate can have at most three prime factors above $10^8$. That leaves four cases, with zero, one, two or three such factors. In the last case at most **69** reference primes can be missing.

The [factor-count argument, §§2–3](round-1/Giuga-8146/Proof.md) combines those four cases with the exact reciprocal identity and a continued-fraction estimate. The [proof guide](PROOF-GUIDE.md) shows where the contradiction enters. The [comparison packet](priority-check/README.md) explains the overlap with previous methods and includes a 13,490-prime example that separates particular tests. That example fails the required congruence at 37.

## Additional results under explicit hypotheses

| If a composite solution satisfies | The argument gives |
| :--- | :--- |
| $n\le 10^{66501}$ | $K\ge 8274$ |
| $K=8146$ | $n>10^{86566}$ and $P>10^{4762}$ |
| $146965$ divides $n$ and $n<10^{235699}$ | $P<\sqrt[3]{n}/1000$ and at least 1,587 prime factors in $[50000,2500000)$ |

The first two rows use [§4.1 and its integer checks](round-1/Giuga-8146/Proof.md). For the last row, read the [quadratic argument](round-1/GiugaQuadratic/GiugaSquareClasses.md) together with the [refinement from 1,584 to 1,587](round-1/GiugaQuadratic-audit/review_quadratic.md). These conditional statements do not raise the general lower bound on the number of digits.

## Start with the factor count

From the repository root, using Python 3.11 with assertions enabled, run

```sh
python -B round-1/Giuga-8146/verify_refinements.py
```

This one command covers the factor count and both size refinements. Compare with the [recorded output](round-1/Giuga-8146/expected_refinements.txt). The [reproduction guide](REPRODUCING.md) covers the separate audit implementations, the large-prime calculation, both parameter scans and the historical comparison.

## Scope and credits

AI agents developed the arguments, generated the code and performed the internal reviews. The [Lean project](GiugaLean/) is a later AI-assisted formalization of the two main bounds. The [original research packets](https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882) predate the Lean proof. There is no external referee report or claim of priority.

The [research packet](round-1/README.md) contains the updated report, editable source, detailed arguments, code, transcripts, internal audits and checksums. The [comparison packet](priority-check/README.md) records the exact earlier inequalities examined and the limits of that comparison. See [sources and data attribution](SOURCES.md) for prior methods, third-party material and licenses.

For a correction, please identify the statement, equation or input involved. For a computational discrepancy, include the command, environment and first differing output line.
