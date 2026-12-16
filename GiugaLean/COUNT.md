# A second proof of the 8,146 count

The target is `Giuga.Second.count` in [SecondCount.lean](SecondCount.lean). The
predicate `Giuga.IsGiugaCounterexample` is defined in `Giuga/Defs.lean`.
It requires a composite natural number at least two satisfying the stated
power-sum congruence. The conclusion counts distinct prime factors.

This proof shares the arithmetic reduction, the certified prefix argument,
the reference data and the Euclidean approximation estimate with the original.
It derives its own allocation inequality, case reduction and exclusion.
The two proofs therefore provide different deductions from common inputs.
They do not constitute independent checks of the generation of those inputs.

## What changes

| Step | Original proof | Second proof |
| --- | --- | --- |
| Allocation | Sum selected claims and deduct the cost of omitted rows | Sum singleton receipts by row and charge a fixed price for every omission |
| Count | Four shortfalls at ranks 225, 190, 150 and 70 give four caps | Only the rank-70 shortfall is used, giving one linear constraint |
| Decomposition | Intersect the reference list first and sort the large additions | Remove the large candidate factors first and extract a minimum only when needed |
| Approximation | Carry a signed numerator through a recurrence on the tail | Recompute the signed numerator at every prefix and identify its error with that prefix's gap |
| Size | Iterate a decimal exponent with a separate cap in each case | Bound the product directly by a power with exponent `3^t`, then use one monotone estimate |

### One price for every omission

Let `S` be the factor list, `s` the number of omitted reference primes,
and `t` the number of entries above 100,000,000. In [SecondCountBudget.lean](SecondCountBudget.lean),
`once` counts a payment to a given recipient at most once using distinctness.
The lemma `payments` uses normality to show that when a row's source is
present its outgoing edges pay nothing. If the source is absent the receipts
are bounded by the amount spent. Thus for any common price `a`, the total
receipts of a row plus its omission charge are at most
`capacity + max(0, a − slack)`. Summing and applying coverage gives

```text
sum of weights + a s ≤ total capacity + total shortfall at a.
```

Take `a = 8,607,879,666`. Combining this with the scaled divisor estimate
and the exact cofactor identity gives a strict inequality because that
identity has an extra one. Under the assumption of fewer than 8,146 factors,
the capacity forces `v = 1`. The residue modulo eight and the same budget
then force exactly 8,138 factors. In particular,

```text
8,607,879,666 s + 996,000,000,000 t < 3,583,241,436,620
s + 115 t ≤ 416.
```

Indeed, 115 times the chosen price is at most the coefficient of `t`, and
417 times the price exceeds the strict upper bound. The relaxed line allows
more omissions than the original caps and still suffices.

### A bound from the current prefix

In [SecondCountTail.lean](SecondCountTail.lean), write `B(X)` for the product of a list and
`R(X)` for the sum of its integer cofactors. The proof derives the append
formula for `R` by scaling division on divisors. Write the reference list as
`C ++ M` and the candidate as `P ++ T`, with `P = C ++ A`. Here `C` is the
common part, `M` the omissions, `A` the additions already taken, and `T` the
remaining additions. Put `g = B(C) B(M)`, `d = R(C ++ M) − g`, `m = B(M)`,
`u = B(A)`, and `z = m u`. At each stage choose `j = R(M) u − m R(A)`.
The new identity in `prefix_estimate` is

```text
j g − z d = m² (B(P) − R(P)).
```

If the tail is nonempty and `q` is its minimum, its cofactor sum satisfies
`q R(T) ≤ |T| B(T)`. The completed identity `R(P ++ T) = B(P ++ T) + 1`
then gives `R(P) ≤ B(P)` and `q |B(P) − R(P)| ≤ 3 B(P)` for at most three
remaining factors. When `0 < z < g`, the shared approximation estimate and
`m² B(P) = z g` imply `q < 10^8 z²`. Absorbing the constant by using
`10^4 z` gives `10^4 z q ≤ (10^4 z)^3`.

Strong induction on the length of the unordered tail proves `envelope`,

```text
g ≤ 10^7 m² (10^4 z)^(3^|T|).
```

For the empty tail the gap is one. If a denominator reaches or exceeds
`g`, the claimed bound already holds, so no approximation is applied beyond
its range. This avoids an inductive hypothesis on the permitted decimal
exponent or the need to transport a signed residual equation.

### A single size comparison

In [SecondCountSplit.lean](SecondCountSplit.lean), the initial list `A` contains only additions at
most `10^8`. Counting the two partitions gives `|A| + t = s + 3`.
Consequently `m ≤ 10^(6s)` and `10^4 z ≤ 10^(14s + 28)`. The budget line
implies `t ≤ 3`. Monotonicity in `s` reduces the remaining arithmetic to a
kernel-checked statement over `Fin 4`, with `s` replaced by `416 − 115t`.
The four resulting exponents are 10,851, 16,345, 25,927 and 28,453. Thus

```text
g ≤ 10^(7 + 12s + (14s + 28) 3^t) ≤ 10^28453 < 10^40732 < g.
```

This contradiction discharges the assumption on the count.

## Exact reuse boundary

- The Hughes library provides `giuga_primeFactors_normal`,
  `IsNormalOddPrimeSet.not_dvd_sub_one`, `giuga_recip_sum_gt_one`,
  `giuga_exists_value`, `giuga_card_mod_eight` and `giuga_prod_primeFactors`.
  The four noncritical branches are discharged by `Prefix.forced`, which
  forces 5, 7 and 13. The new entry point transfers the finite-set identity
  directly to the list and derives list normality and divisibility. It
  does not invoke `FromPowerSum` or construct `Local.Factors`.
- `Local.divides_product` supplies the elementary divisibility of a list's
  product by a member. The core predicate comes from `Interval`.
- `Count` provides the weight, cofactor, large-count and allocation definitions
  and the generic inequality `divisor_weights`. The new proof derives
  strictness directly from the cofactor identity. It does not invoke
  `strict_budget`, `allocation_bound`, `shortfall_bound`, `four_costs`,
  `critical_budget` or `count_cases`.
- The new lemmas `known_small` and `covers` use normality, a check over
  `Fin 17`, a kernel check of the first three reference members and
  `Reference.coverage` for the larger entries. `Critical.allocation` and
  `Critical.missing_eq` link the list to the checked rows.
  Only `Critical.cap_checked` and `Critical.sf70` are consumed as numerical row bounds. The other
  shortfall theorems are present in the imported module and unused here.
- `Reference` supplies `distinct`, `bounds`, `primes_length`, `product_eq`,
  `cofactor_eq` and `g_lower`. The approximation is `Reference.approx` from
  `ReferenceCF`, via the existing checked Euclidean divisions.
- No import of `FactorCount`, `Bounds`, `Decompose` or `Recurrence` is needed.
  No original headline theorem, advance lemma or exclusion theorem is used.

## Verification

Run the following command from `GiugaLean` with the pinned dependencies.

```sh
lake env python3 verify.py --target SecondCount --jobs 1
```


This command checks the concrete theorem with the complete prefix, allocation and approximation certificates. For the comparison against the first proof, see [the audit guide](SECOND-PROOF.md).
