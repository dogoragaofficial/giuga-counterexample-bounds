# Appendix C. The interval count and the largest-prime estimate

Both results assume that `n` is a composite integer at least two satisfying Giuga’s power-sum congruence, that `146965 ∣ n` and that `n < 10^235699`. The divisibility condition supplies the five primes 5, 7, 13, 17 and 19. The size inequality is strict.

| Theorem | Conclusion | Additional trust beyond the standard Lean axioms |
|---|---|---|
| [`Giuga.AppendixC.power_sum_1587`](AppendixC.lean) | At least 1,587 distinct prime factors lie in `[50000, 2500000)`. | None |
| [`Giuga.AppendixC.power_sum_cube`](AppendixCSieveFinal.lean) | Every prime factor `p` satisfies `10^9 * p^3 < n`. | One compiled decision, `Giuga.AppendixC.Sieve.scanned` |

[FinalResults.lean](FinalResults.lean) combines the interval count with the inequality for the largest prime factor `P` in `Giuga.Final.conditional`. The latter inequality is equivalent to `P < n^(1/3) / 1000`. The separate interval theorem avoids the compiled decision.

## Why at least 1,587 factors lie in the interval

[AppendixCStars.lean](AppendixCStars.lean) groups the eligible primes below 50,000 into 1,620 stars. Each star consists of a center and its leaves. The center divides each leaf minus one, so a valid factor set containing the center contains none of those leaves. Their combined weight is at most the weight of the center. This bounds a star’s contribution by the center’s weight, even if the center is absent.

For each prime `p` the fee is `ceil(10^12 / p)`. The five mandatory primes pay their full fee. Other small primes receive an allowance of `19048 * floor(log₂ p)`. The kernel checks the coverage, incompatibilities, weight inequalities and total small-prime budget of 953,807,729,147.

[AppendixCCount.lean](AppendixCCount.lean) uses `n < 10^235699 < 2^782976` to bound the sum of the binary logarithms rounded down by 782,975. Each prime in the interval adds at most 19,714,280 beyond its allowance. Primes at or above 2,500,000 need only the allowance. With at most 1,586 factors in the interval, the total fee would satisfy

```text
953807729147 + 19048 × 782975 + 19714280 × 1586 = 999988685027 < 10^12.
```

The sum of reciprocals of the prime factors exceeds one, so their total fee exceeds `10^12`. This contradiction proves the count, including the lower endpoint and excluding the upper endpoint.

## Appendix C.1. Excluding small quotients

[AppendixCQuotient.lean](AppendixCQuotient.lean) proves that each prime factor `p` has a positive integer `j` with `n / p = 1 + j * p * (p - 1)`. Every other prime factor `r` must pass all three tests.

1. `r` does not divide `j`.
2. `j * (j - 4)` is a square modulo `r`.
3. If `j ≡ 4 (mod r)`, then `j + 8r ≡ 4 (mod r²)`.

When `p > 10^9`, all five mandatory primes and every factor below 1,600,000 differ from `p`. These smaller factors constrain the possible quotients.

**The weight bound.** The [star construction](AppendixCSieveCore.lean), [coverage proof](AppendixCSieveCoverage.lean) and [packed data](AppendixCSieveData.lean) cover 61,560 eligible primes outside the five mandatory primes, grouped into 36,441 stars. Here the allowance is `31250 * floor(log₂ r)`. At and above 1,600,000 it covers the entire fee. The centers cost 486,292,112,175 in total. If a center fails a necessary test, only its leaves can contribute, so the difference between the center weight and the total leaf weight can be deducted. The kernel checks the packing and the [390 selected deductions](AppendixCScanData.lean).

**The contradiction.** [AppendixCSieve.lean](AppendixCSieve.lean) proves that any feasible selection with total deductions `S` must satisfy `444297171858 + S < 486292112175`. Thus `S < 41994940317`. The scan proves the slightly stronger exclusion `S > 41995410067` for every surviving quotient in the range from 1 through 1,000,000,000, inclusive.

**Coverage of the scan.** [AppendixCScanCore.lean](AppendixCScanCore.lean) writes `j = b + 146965 * q`, with `0 ≤ b < 146965` and `0 ≤ q < 6805`. The first two tests on the five mandatory primes depend only on `b`. The scan checks the lift on the reconstructed `j` and then tests the selected centers until the deductions strictly exceed the target. [AppendixCScanTest.lean](AppendixCScanTest.lean) and [AppendixCScan.lean](AppendixCScan.lean) prove that a quotient satisfying the mathematical conditions cannot be missed.

[AppendixCScanEval.lean](AppendixCScanEval.lean) uses `native_decide` once to evaluate the full Boolean search. This step relies on Lean’s compiler and runtime. [AppendixCSieveFinal.lean](AppendixCSieveFinal.lean) supplies the resulting `power_sum_excludesSmall` theorem to `cube_of_exclusion`. The final statement has no external sieve hypothesis. For `p > 10^9` the quotient must exceed `10^9`, which gives the strict cubic inequality. For smaller `p`, including the boundary, the interval count gives `n ≥ 2^1587 > 10^36`.

## Reproduce the results

Prepare the [pinned environment](../REPRODUCING.md). From `GiugaLean`, run the full build and dependency audit.

```sh
lake env python3 -B final_replay.py --jobs 2
```

The standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit checks the interval theorem separately. For the cubic bound it additionally requires exactly `Giuga.AppendixC.Sieve.scanned._native.native_decide.ax_1_1`.

From the repository root, `python3 -B tools/check_quotients.py GiugaLean` independently reconstructs the stars and the 390 deductions, enumerates the lifted residue classes by the Chinese remainder theorem and checks square residues with Euler’s criterion. See the [numerical report](../NUMERICAL-REPLAY.md) for the counts and the separate original C# scans. Neither program is required by the Lean build.

For optional data regeneration, run `python3 -B generate_appendix_c.py .` and `python3 -B generate_scan.py` in the `GiugaLean` directory of a disposable copy. They write `AppendixCStars.lean` and `AppendixCScanData.lean` respectively. Run `python3 -B generate_packing.py` last. It writes the four `AppendixCPacking` modules and `AppendixCSieveData.lean`. Compare the regenerated files with the originals.
