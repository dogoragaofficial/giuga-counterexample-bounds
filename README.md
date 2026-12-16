# Giuga’s conjecture · Bounds on a possible counterexample

**Research note · 16 December 2026 · Independent review invited**

[Four-page report (PDF)](round-1/Giuga-report.pdf) · [Proof guide](PROOF-GUIDE.md) · [Run the calculations](REPRODUCING.md) · [Comparison with earlier work](priority-check/README.md)

Giuga asked whether a composite integer $n>1$ can satisfy

$$
\sum_{a=1}^{n-1}a^{n-1}\equiv -1\pmod n.
$$

Every prime passes this test. **The conjecture remains open.** This repository gives computer-assisted arguments for two restrictions on any composite that could pass it.

| Quantity | Earlier reported bound | Proposed bound | Where to check |
| :--- | :--- | :--- | :--- |
| Number of distinct prime factors $K$ | [Hughes, ed. 7](https://mathdiscoveries.org/results/giuga) · at least 8,138 | **At least 8,146** | [Argument](round-1/Giuga-8146/Proof.md) · [Internal audit](round-1/Giuga-8146-audit/Audit.md) |
| Largest prime factor $P$ | [Grau and Sánchez Galán, Theorem 4](https://arxiv.org/pdf/2612.08266v1#page=3) · greater than 721,282 | **At least 740,189** | [Product bound](round-1/Giuga-740000/PROOF.md) · [Final step](round-1/Giuga-740000-audit/review740.md) |

Both proposed bounds apply whether or not $146965$ divides $n$. The scripts check finite inequalities used in the arguments. The mathematical notes explain why they apply to candidates of arbitrarily large size.

## The step to scrutinize

Hughes exhibits a set of 8,138 primes satisfying seven relaxed conditions. To exclude **every** set of that size, we compare a candidate with a reference set of 8,135 primes. The more very large primes the candidate contains, the fewer reference primes it can omit. With exactly three factors above $10^8$, for example, at most **69** reference primes can be missing.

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

AI agents developed the arguments, generated the code and performed the internal reviews. The proposed improvements have no external referee report or Lean formalization. Historical priority remains undetermined. The earlier authors’ Lean results do not certify these extensions.

The [research packet](round-1/README.md) contains the original report, editable source, detailed arguments, code, transcripts, internal audits and checksums. The [comparison packet](priority-check/README.md) records the exact earlier inequalities examined and the limits of that comparison. See [sources and data attribution](SOURCES.md) for prior methods, third-party material and licenses.

For a correction, please identify the statement, equation or input involved. For a computational discrepancy, include the command, environment and first differing output line.
