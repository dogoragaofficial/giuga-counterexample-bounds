# Appendix A. Size bounds from the prime count

Let `n` be a composite integer at least two satisfying Giuga’s power-sum congruence. Write `K` for its number of distinct prime factors and `P` for its largest prime factor. The three theorems in [FinalAppendixA.lean](FinalAppendixA.lean) each take `Giuga.IsGiugaCounterexample n` and the single additional hypothesis in the table.

| Theorem | Additional hypothesis | Conclusion |
|---|---|---|
| `Giuga.Final.exact_count` | `K = 8146` | `n > 10^86566` and `P > 10^4762` |
| `Giuga.Final.low_count` | `K ≤ 8273` | `n > 10^66501` and `P > 10^332` |
| `Giuga.Final.count_of_size` | `n ≤ 10^66501` | `K ≥ 8274` |

The last implication includes equality at the size cutoff. [FinalResults.lean](FinalResults.lean) includes all three in `Giuga.Final.all_bounds`, starting from the explicit power sum. To inspect the dependencies of Appendix A alone, use the three separate declarations above.

## From the power sum to the two budgets

[AppendixAPrefix.lean](AppendixAPrefix.lean) shows that `K ≤ 8273` forces the factors 5, 7 and 13 and the identity `∑ (n / p) = n + 1` over the distinct prime divisors. The count modulo eight then gives `K ≤ 8266`. This explains the internal name `case8266`. At most 131 factors exceed 100,000,000, and at most 11 do so when `K = 8146`.

Let `s` count the missing primes from the fixed list of 8,135 reference primes. Let `t` count factors above 100,000,000. For each allocation, the budget charges the sum of the first `s` sorted unused capacities plus `996000000000 * t`. The charge must be strictly less than the available reserve. [AppendixABase.lean](AppendixABase.lean) verifies the 904 cheapest entries at the original cutoff of 321,053, with multiplicity. The theorem `original_budget` applies this first budget to the actual factors.

The second budget uses the same omissions. [AppendixAEnlargedData.lean](AppendixAEnlargedData.lean) extends the allocation through 368,000 with 1,036 extra sources and 1,078 extra recipients. [Coverage](AppendixAEnlargedCover.lean) and [allocation](AppendixAEnlargedAllocation.lean) connect the extended rows to eligible factors. [AppendixAEnlargedCosts.lean](AppendixAEnlargedCosts.lean) proves that a sorted prefix of the unused capacities bounds the cost of any choice of omissions from below.

| Cutoff | Count ceiling used | Reserve | Sorted costs checked | Maximum omissions |
|---:|---:|---:|---:|---:|
| 334,000 | 8,146 | 17,065,904,161,620 | 281 | 280 |
| 368,000 | 8,266 | 204,459,800,493,080 | 904 | 903 |

[AppendixAEnlargedChecks.lean](AppendixAEnlargedChecks.lean) checks divisibility, row capacity, the reserve and the exact sorted costs with `decide +kernel`. The full prefix exhausts the reserve in each case. [AppendixAEnlarged.lean](AppendixAEnlarged.lean) uses these certificates to derive `enlarged8146` and `enlarged8266`. Neither budget needs to be supplied by the caller of the final results.

## From the budgets to the size bounds

1. **Split the factors.** [AppendixABridge.lean](AppendixABridge.lean) partitions the reference primes and the actual factors into their common part, omissions and additions. Write `H`, `V` and `U` for the respective products. Then `n = H * U` and the reference product is `g = H * V`. The common primes include 5, so the least common multiple `l` of their predecessors is even.
2. **Compare the products.** [AppendixABridgeArithmetic.lean](AppendixABridgeArithmetic.lean) derives `U ≡ c * V (mod H * l)`. [AppendixACF.lean](AppendixACF.lean) computes the reference predecessor lcm, checks the two congruences defining `c` and bounds the Euclidean quotients by 54,225 in 52 blocks of at most 2,048 divisions. Only an upper bound is needed.
3. **Bound every omission count.** [AppendixAProducts.lean](AppendixAProducts.lean) bounds the loss in the lcm, the product of omissions and the product of additions. The theorem `candidate_inputs` in the bridge constructs its `Inputs` from the actual factors and the two budgets. [AppendixA.lean](AppendixA.lean) proves the product inequalities in (23) and checks five intervals in the first case and fifteen in the second. Each interval uses the smaller endpoint for the power of four and the allowable large-factor count, and the larger endpoint for the omitted-product bound. [AppendixAData.lean](AppendixAData.lean) stores these endpoints.

## Reproduce the proof

Prepare the [pinned environment](../REPRODUCING.md). From `GiugaLean`, run the full build and dependency audit.

```sh
lake env python3 -B final_replay.py --jobs 2
```

The audit allows only `propext`, `Classical.choice` and `Quot.sound` for the three Appendix A conclusions. It checks the enlarged certificates separately. No Python generator is needed for the Lean proof.

For an independent arithmetic reconstruction, run `python3 -B tools/check_allocations.py GiugaLean` from the repository root. See the [numerical report](../NUMERICAL-REPLAY.md) for the comparison. To regenerate the data, use a disposable copy of the checkout, run these commands from its `GiugaLean` directory and compare the resulting `AppendixACF.lean`, `AppendixAData.lean` and `AppendixAEnlargedData.lean` with the originals.

```sh
python3 -B generate_appendix_a.py ..
python3 -B generate_ranges.py ..
python3 -B generate_enlarged.py
```
