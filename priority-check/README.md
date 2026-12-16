# Giuga priority check

16 December 2026 | Internal computation, unrefereed

**Conclusion.** Neither 8,146 factors nor a prime factor at least 740,189 is an immediate consequence of the particular numerical certificates checked here. The underlying techniques have close precedents. The strongest evidence for additional work is an explicit prime set that survives the earlier height estimates and fails a specific mixed congruence inequality used in Round 1. This is a comparison of specified tests, not a proof of historical priority, and it does not resolve Giuga's conjecture.

Write K for the number of distinct prime factors and P for the largest prime factor of a hypothetical composite solution. A normal set contains no two distinct primes p,q with p dividing q−1.

## The factor count

[Hughes, edition 7, Theorems 2–4, Lemma 11, Propositions 12 and 14, §§4.2–4.5](https://mathdiscoveries.org/static/papers/giuga/2026-12-07-v7/giuga-2026-12-07-v7-paper.pdf#page=5) gives the greedy 8,135-prime set G and a seven-rule example W with 8,138 primes. Table 2 gives max W = 321,169 and a cofactor congruent to 2 at 5. W demonstrates sharpness only under the relaxed rules. It does not satisfy the later size and largest-prime bounds.

[The actual Lean count prices](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/blob/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLeanCertL5.lean#L27-L36) use [the count field and scale in the engine](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/blob/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLeanEngine.lean#L353-L426). Before rounding they imply K > 8134.12331841 on the critical branch. At K = 8138, retaining the negative tail in the count inequality leaves less than 3.87668159 for the sum of omitted residual weights and penalties above the cutoff. Each factor above 10^8 costs more than 1 − 325078/10^8. Thus at most three such factors are already implicit. When there are three, the remaining allowance is less than 0.88643393. Sorting the stored unspent weights on the 8,132 optional members of G, the first 3,104 sum to 0.88410333 and the first 3,105 to 0.90611373. This extraction gives fewer than 3,105 omissions. It is not an optimality statement about the whole graph. Round 1's different allocation gives fewer than 70 in this case.

[Grau and Sánchez Galán, supplementary §S6.2, Proposition S6, equation (S8), pp. 28–29](https://arxiv.org/pdf/2612.08266v1#page=28) already compare missing and added factors by continued fractions and iterate a cubic size bound. Their seven required outside factors refer to a particular set of 12,090 primes. It drops 129 members from G and adds 4,084 primes above 10^7. W already has 133 primes outside that set. Seven cannot simply be added to 8,138 or 8,135. Round 1 groups smaller additions into the initial denominator, bounds omissions jointly with the number of very large additions, and runs the recurrence only on the latter. The modulo-eight step to 8,146 is then immediate.

An additional precedent is the [2 December Hexagon preprint, Lemmas 3.2 and 4.1 and §4, pp. 4–6](https://hexagonmath.org/pdf/2612.00263v1#page=4). It already combines a reference set, omission bounds via weighted flows and a Euclidean test on the changed product under a size or prime cap. Its Theorem 1.1 gives n > 10^43750 and P > 475000. The individual ideas should not be claimed as new.

## The largest prime

[Grau and Sánchez Galán, Theorems 2–4](https://arxiv.org/pdf/2612.08266v1#page=3), [§3.3, Lemma 5](https://arxiv.org/pdf/2612.08266v1#page=9) and [§S3.3, equation (S3)](https://arxiv.org/pdf/2612.08266v1#page=21) supply the preceding bounds. The table shows all eight [computed upper bounds](repricing-output.txt) on the reciprocal sum for the critical prefix {5,7,13}. Only an upper bound at most one excludes a candidate. The original multipliers are unchanged. Graph prices are recomputed. Values shown are rounded for display.

| Conditions applied | Cap on P | Upper bound |
|---|---:|---:|
| Original §S3.3 | 721,282 | 0.999994926153 |
| Original §S3.3 | 740,188 | 1.003177142709 |
| Ordinary Giuga case, trial $10^{65319}$ | 721,576 | 0.999995285808 |
| Same | 721,577 | 1.000002276033 |
| Same | 740,188 | 1.003141912328 |
| Ordinary case, Theorem 2 trial and first homogeneous height | 721,738 | 0.999996994806 |
| Same | 721,739 | 1.000004000151 |
| Same | 740,188 | 1.003114547738 |

For the ordinary case the defect allowance of 22d in (S3) vanishes. Theorem 2 allows the trial X = 5 × 10^65319. The first table uses the same assigned divisor as the first homogeneous estimate on p. 10. Its height bound of 2,310,934 bits at X extends to larger n after normalization because each absolute coefficient sum divided by n^10 decreases weakly and the outer absolute form is homogeneous of degree ten. The logarithm lower bound used is 65319 × 3.32192 + 2.32192. For the other fourteen prefixes even 0.98447 + 456/721282 is below one. This gives **P ≥ 721,739** by a short recombination of existing estimates, conditional on their correctness. This is our extrapolation, not a theorem quoted from the paper or a claim of optimality.

## An integer example separating the tests

The explicit list in primes.txt contains **13,490 primes**, largest **740,123**. Their product n has **72,082 digits**. A linear relaxation guided the search for compatible primes. After discarding fractional choices, a finite subset search matched reciprocal and congruence conditions. The verifier uses only the resulting integers.

- All seven rules in Hughes §4.4 hold. In particular 1 < sum(1/p) < 1 + 1/740123, so deleting any prime takes the sum below one.
- The size, required factors, progression (S1), and large-factor counts of Grau and Sánchez Galán, Theorems 2–4, hold. The complete local congruences hold at 5, 7, 13, 17, 19, 23 and 59. At 37 the cofactor is 2 modulo 37. **The example is not a solution.**
- For each tested row family let D be the product of the credited powers, d the degree and a the largest absolute leading coefficient. The verifier checks D < a n^d. For any positive trial X the coefficient height H(X) is at least a X^d. Thus D < H(X)(n/X)^d, which suffices for (S3) even without the defect allowance. This holds for all ten Python cap tables and all eleven Lean cap columns. It also holds for the 16 original and 26 refined tables on the main size branch, which overlap. The two normalized homogeneous height inequalities follow from the pure first-coordinate term alone, using absolute values. No divisibility of the actual polynomial values at this n is asserted.
- A nonnegative reweighting of these same inequalities and any valid bound based only on incompatible pairs cannot exclude this support. In contrast, the Round 1 mixed congruence system in high-512.json excludes it. With g the product of the listed black primes and ℓ the product of the listed layers, put M = g²ℓ and E = gcd(g,n)² gcd(ℓ,λ(n)), where λ(n) is the lcm of p−1 over the selected primes. The checker verifies E² > 2^55980 × 2^32 M n. For an actual solution we would have E² < 2^32 M n.

For the last implication let Δ = sum(g/p) over the black primes. Choose c with cΔ ≡ 1 modulo g and cg ≡ 1 modulo ℓ. Put N = gℓ. A solution has n ≡ gc modulo E by the local conditions. For d = M/E this gives dn/M ≡ dc/N modulo one. If d < N, the largest Euclidean quotient A of N,c gives distance to an integer greater than 1/(2^32 d) because 4(A+1) < 2^32. Indeed, for 2d < N take the first convergent of denominator b > 2d. Then b ≤ 2d(A+1) and the distance is at least 1/b − d/b² > 1/(2b). For 2d ≥ N use 1/N. Hence n > M/(2^32 d²). For d ≥ N the latter follows from M/N² = 1/ℓ. The basic case with ℓ = 1 is already visible in Proposition S6. The distinguishing work uses many mixed moduli, apportions shared predecessor powers, and bounds the product of primes above a cutoff.

This comparison does not address every consequence of the complete congruences, other choices of auxiliary polynomials, reassignments of divisibility credits, new case splits, or unpublished work. This historical comparison is separate from the [Lean proof of the two main bounds](../GiugaLean/Bounds.lean). The comparison itself has not been formalized or externally reviewed.

## Reproduction

Run the commands below from `priority-check` with Python 3.11 or later and assertions enabled. The paths below assume both downloaded inputs are in this directory. For inputs at the repository root, use the [root instructions](../REPRODUCING.md#separate-comparison-with-earlier-work). No third-party packages are needed. The scripts do not download data or run archive code.

1. Run `python check.py` for the local example and mixed system. The mixed-system input is the bit 512 subset of the high design in the original Round 1 verifier. Its continued-fraction calculation is repeated here.
2. Download [Giuga.zip from the authors’ Zenodo v1 archive](https://doi.org/10.5281/zenodo.24840798). Pass it unchanged to `python check.py Giuga.zip` for all table checks and `python reprice.py Giuga.zip` for the cap evaluations. Both scripts check its SHA-256 digest. The public tables are inputs to this comparison. Their original proof of validity is not rerun. In the pricing output −1 denotes the Theorem 2 trial with the first homogeneous height.
3. Download [MaxLeanCertL5.lean at the checked commit](https://raw.githubusercontent.com/mathdiscoveries/giuga-conjecture-counterexample/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLeanCertL5.lean) and run `python hughes.py MaxLeanCertL5.lean`. The count check decodes the integer prices and verifies the edge and capacity conditions. It does not assume the size-price field is a count price.
