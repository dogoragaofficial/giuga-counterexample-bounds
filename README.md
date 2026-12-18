# Giuga’s conjecture · Bounds on a possible counterexample

**[Read the full paper on GitHub](paper/README.md)** · **[Open the 29-page PDF](paper/Giuga-Prime-Factor-Bounds.pdf)** · [Original four-page summary](round-1/Giuga-report.pdf)

**Mathias Lin** · *Prime factors of a possible counterexample to Giuga’s conjecture* · 18 December 2026

The [PDF](paper/Giuga-Prime-Factor-Bounds.pdf), [GitHub text](paper/README.md) and [offline HTML](paper/Giuga-Prime-Factor-Bounds.html) share [one source](paper/source/Giuga.md). For the HTML edition choose **Download raw file**. The four-page summary is an earlier research note.

Mathias Lin directed the project. AI agents developed the arguments, wrote the code and manuscript, and performed the internal checks. Independent mathematical review and confirmation of originality are outstanding.

See [what changes from earlier work](paper/README.md#contribution), [one worked graph row](paper/README.md#walkthrough) and [what the computer checks](paper/README.md#certificates). [Appendix B.1](paper/README.md#proofmap) links each theorem to its Lean declaration and gives commands to check it. [Appendix C](paper/README.md#quadratic) treats the separate conditional result about 1,587 prime factors.

[Compare both Lean proofs](GiugaLean/SECOND-PROOF.md) · [Rebuild](REPRODUCING.md#lean-verification) · [Paper source](paper/source/) · [Proof guide](PROOF-GUIDE.md) · [Comparison with earlier work](priority-check/README.md)

Giuga asked whether a composite integer $n>1$ can satisfy

$$
\sum_{a=1}^{n-1}a^{n-1}\equiv -1\pmod n.
$$

Every prime passes this test. **The conjecture remains open.** This repository gives computer-assisted arguments for two restrictions on any composite that could pass it.

| Quantity | Earlier reported bound | Proposed bound | Where to check |
| :--- | :--- | :--- | :--- |
| Number of distinct prime factors $K$ | [Hughes, ed. 7](https://mathdiscoveries.org/results/giuga) · at least 8,138 | **At least 8,146** | [Argument](round-1/Giuga-8146/Proof.md) · [Internal audit](round-1/Giuga-8146-audit/Audit.md) |
| Largest prime factor $P$ | [Grau and Sánchez Galán, Theorem 4](https://arxiv.org/pdf/2612.08266v1#page=3) · greater than 721,282 | **At least 740,189** | [Product bound](round-1/Giuga-740000/PROOF.md) · [Final step](round-1/Giuga-740000-audit/review740.md) |

Both bounds apply to every composite solution, with no upper limit on $n$ and no requirement that $146965$ divide $n$. **Lean verifies both main bounds using only its three standard axioms.** See [the theorem from the original power sum](GiugaLean/StrengthenedBounds.lean) and [its assumption report](GiugaLean/supplement-audit.txt).

## What Lean proves in this edition

[**Read the combined theorem**](GiugaLean/FinalResults.lean) · [Final assumption list](GiugaLean/final-audit.txt) · [Full verification runs](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/workflows/full-verification.yml)

`Giuga.Final.all_bounds` starts with $n\ge2$, compositeness and the power sum. It includes both main bounds and the additional results below. The divisibility, size and factor-count restrictions appear as explicit implications. No external calculation is assumed as a hypothesis.

| Conclusion | Compiled calculations used by Lean |
| :--- | :--- |
| $K\ge8146$, the missing-core results, all [Appendix A results](GiugaLean/APPENDIX-A.md) and the [1,587-factor count](GiugaLean/APPENDIX-C.md) | None. Only standard axioms. |
| $P\ge740189$ in the [strengthened proof](GiugaLean/StrengthenedBounds.lean) | None. The kernel verifies [all 20 mixed systems](GiugaLean/KernelSystemsProof.lean). |
| $10^9P^3<n$ under the [Appendix C assumptions](paper/README.md#discounts) | One exhaustive test of the quotient range |

The [two new proofs](PROOF-GUIDE.md#checking-the-mixed-systems) replace the last compiled decisions for the largest-prime lower bound. [SupplementAudit](GiugaLean/SupplementAudit.lean) checks that the new statements agree with the archived ones. Only the conditional cubic inequality in the combined theorem still relies on Lean’s compiler and runtime. The [numerical replay](NUMERICAL-REPLAY.md) provides a separate arithmetic check. The [full build](REPRODUCING.md#lean-verification) checks the source, statements and exact lists of assumptions.

## How the two archived proofs compare

The [first proof](GiugaLean/Bounds.lean) and [second proof](GiugaLean/SecondBounds.lean) start from the power sum above. Lean checks that the two combined theorems have exactly the same hypotheses and conclusions. The [comparison](GiugaLean/CompareProofs.lean) also checks the way the arguments are bound. A separate import check excludes the original result modules from the second proof.

- **At least 8,146 distinct prime factors.** Both [the original proof](GiugaLean/FactorCount.lean) and [the new argument using one inequality](GiugaLean/COUNT.md) use only Lean’s three standard axioms.
- **A prime divisor of at least 740,189.** The [first proof](GiugaLean/LargestPrime.lean) relies on 24 compiled checks. The [second](GiugaLean/PRIME.md) reduces this to 20 and derives a contradiction between at most six and at least ten factors in the same interval. Both rely on Lean’s compiler and runtime for those checks.

The two proofs share mathematical lemmas and numerical certificates. See [what is shared](GiugaLean/SECOND-PROOF.md), the [original log](GiugaLean/verification.txt#L126-L159), the [comparison log](GiugaLean/comparison.txt) and [GitHub verification runs](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/workflows/lean.yml).

## Archived verification record

The [successful GitHub run](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379) rebuilt both derivations at [`4701e7c`](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969). The [verification tag](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/lean-verified-4701e7c) points to that same commit. Later paper revisions preserve those proof files. The [proof archive](https://github.com/dogoragaofficial/giuga-counterexample-bounds/archive/4701e7c39ff330b94535b0a96b0bc94034a51969.zip) contains the verified inputs. The [current edition](paper/) adds the strengthened derivation and formal proofs of the appendices. The historical run covers only the archived files. A shallow clone may omit the historical commit.

In a current checkout or an extracted ZIP of the paper edition, run these checks from the root with Python 3.11. No Lean installation is needed for these commands.

```sh
python -B tools/check_release.py
python -B tools/check_vertex.py
python -B tools/check_tables.py --taylor
```

The first checks the [release manifest](RELEASE.sha256) and compares 144 files, including all 79 archived Lean modules, with the verified snapshot. The second reproduces the worked example at prime 103. The third compares the published coefficients and rule tables with their Lean encodings and checks the Taylor divisibilities. For a full proof build or the optional external archive comparison, see [Reproducing the proofs](REPRODUCING.md).

## The step to scrutinize

Hughes exhibits a set of 8,138 primes satisfying seven relaxed conditions. To exclude **every** set of that size, we compare a candidate with a reference set of 8,135 primes. An 8,138-factor candidate can have at most three prime factors above $10^8$. That leaves four cases, with zero, one, two or three such factors. In the last case the [first proof](paper/README.md#firstcount) allows at most **69** missing reference primes. The [second proof](paper/README.md#count) uses a single inequality and allows **71**. Even that weaker limit suffices for the [contradiction](paper/README.md#completion).

The [factor-count argument, §§2–3](round-1/Giuga-8146/Proof.md) combines those four cases with the exact reciprocal identity and a continued-fraction estimate. The [proof guide](PROOF-GUIDE.md) shows where the contradiction enters. The [comparison packet](priority-check/README.md) explains the overlap with previous methods and includes a 13,490-prime example that separates particular tests. That example fails the required congruence at 37.

## Additional results under explicit hypotheses

**Also checked in Lean.** If at least one of 5, 7 and 13 does not divide the composite solution, then at least **434** of its prime factors exceed 740,000 and **$P\ge746231$**. See [the two corollaries](GiugaLean/SecondBounds.lean) and [the interval count](GiugaLean/SecondWindow.lean). This leaves the general bound unchanged.

Lean also proves the following conditional results. See [Appendix A](paper/README.md#sizes) and [Appendix C](paper/README.md#quadratic).

| If a composite solution satisfies | The argument gives |
| :--- | :--- |
| $n\le 10^{66501}$ | $K\ge 8274$ |
| $K\le8273$ | $n>10^{66501}$ and $P>10^{332}$ |
| $K=8146$ | $n>10^{86566}$ and $P>10^{4762}$ |
| $146965$ divides $n$ and $n<10^{235699}$ | $P<\sqrt[3]{n}/1000$ and at least 1,587 prime factors in $[50000,2500000)$ |

The first three rows use [§4.1 and its integer checks](round-1/Giuga-8146/Proof.md). For the last row, read the [quadratic argument](round-1/GiugaQuadratic/GiugaSquareClasses.md) together with the [refinement from 1,584 to 1,587](round-1/GiugaQuadratic-audit/review_quadratic.md). These conditional statements do not raise the general lower bound on the number of digits.

## Start with the factor count

From the repository root, using Python 3.11 with assertions enabled, run

```sh
python -B round-1/Giuga-8146/verify_refinements.py
```

This one command covers the factor count and both size refinements. Compare with the [recorded output](round-1/Giuga-8146/expected_refinements.txt). The [reproduction guide](REPRODUCING.md) covers the separate audit implementations, the large-prime calculation, both parameter scans and the historical comparison.

## Scope and credits

The [Lean project](GiugaLean/) is an AI-assisted formalization of the main and conditional bounds. The [original research packets](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/c380a2bc2a2217d52f0a9882e7815290a34e5882) predate the Lean proof. There is no external referee report or claim of priority.

The [research packet](round-1/README.md) contains the updated report, editable source, detailed arguments, code, transcripts, internal audits and checksums. The [comparison packet](priority-check/README.md) records the exact earlier inequalities examined and the limits of that comparison. See [sources and data attribution](SOURCES.md) for prior methods and [licenses and reuse](LICENSES.md) for the scope of each license.

To cite the manuscript, use [the citation record](CITATION.cff). Identify the proof revision separately when reporting a verification run.

For a correction, please identify the statement, equation or input involved. For a computational discrepancy, include the command, environment and first differing output line.
