# Arithmetic replay

The 16 December 2026 replay used 64-bit Windows, Python 3.11.16, gmpy2 2.3.2 and the .NET Framework 4.x compiler. The [Lean build](GiugaLean/final_replay.py) checks theorem statements and dependencies separately. An arithmetic match alone cannot establish priority or remove a dependence on compiled Lean code.

## Original calculations and source comparisons

| Calculation | Result |
|---|---|
| Factor count and independent reconstruction | Both 17-line outputs matched. The reference set has 8,135 primes. The two enlarged cutoffs give size exponents 86,566 and 66,501 and largest-prime exponents 4,762 and 332. |
| Largest-prime certificates | The 53-line output and the 31-line congruence and 12-line bounds audits matched. The audits included all 30 direct reconstructions. |
| Second proof | The six eligible primes above 740,000 and below 740,189 have a 117-bit product. With that product bound, the small and high designs require at least 90 and 10 primes above 740,000, respectively. |
| Polynomial tables | All 22 coefficients, 49,230 ordered rules and 232,766 Taylor divisibilities matched. Vertex 103 also reproduced the stated edge weight. |
| Original quadratic scans | The ranges through 100,000,000 and 1,000,000,000 left 1,899,475 and 5,049,305 candidates, respectively. All were excluded. The independent 13-line transcript also matched and sharpened the interval count from 1,584 to 1,587. |
| Prior work and source data | All three comparison transcripts matched. Four embedded files matched the Zenodo archive. The 13 imported Hughes sources, license and fifth certificate digest matched the pinned upstream revision. |

## Strengthened largest-prime proof

[check_credits.py](tools/check_credits.py) reads the packed Lean data in place. It shares the table parsers and binomial expansion in [check_tables.py](tools/check_tables.py) and runs no graph or funding generator. It reconstructs both designs in [StrengthenedBounds.lean](GiugaLean/StrengthenedBounds.lean), which split at `n = 10^65319`.

| Replayed data | Small design | High design |
|---|---:|---:|
| Mixed congruence systems | 10 | 10 |
| Euclidean divisions | 1,600,604 | 1,859,170 |
| Largest Euclidean quotient | 47,438,781 | 4,813,484 |
| Predecessor layers | 4,608 | 5,760 |
| Funded shares | 5,041 | 7,226 |
| Vertex rows | 34,117 | 34,117 |
| Edges | 16,943 | 17,792 |
| Reconstructed numerator | `13407034777034876480536220160` | `13408129933023418621100648182` |

Both designs use the same 34,117 eligible primes, 49,230 polynomial rules and 232,766 Taylor divisibilities. The replay bounds the logarithms at 38,307 distinct bases by rounding outwards on a grid with denominator `2^80`. It checks the following numerical inputs to the proof.

| Lean declarations | Integer calculation |
|---|---|
| `Systems.Kernel.checkedSmall` and `Systems.Kernel.checkedHigh` | Congruences from the Chinese remainder theorem, sizes, pairwise coprimality and bounds on Euclidean quotients |
| `Strengthened.Fund.small_credits` and `Strengthened.Fund.high_credits` | Cost of each layer from divisibility of predecessors by the specified prime power, and the shares paid from that layer |
| `Strengthened.tests0` and `Strengthened.tests1` (kernel proofs of the archived `Heights` tests) | Taylor divisibilities at the packed bases, using the actual polynomial coefficients, and lower logarithm bounds |
| `Strengthened.Poly.small₀`, `small₁`, `high₀` and `high₁` | Polynomial credits computed by accumulating all rules at their destinations |
| `Strengthened.smallVertices` and `Strengthened.highVertices` | Exact congruence and polynomial payments, incident edge lists, charges and spare capacities |

Every edge satisfied its divisibility condition and appeared in both endpoint lists. Both reconstructed numerators satisfied the inequality for the 117-bit product bound. Runs with gmpy2 and with Python’s built-in integers produced identical ten-line transcripts.

A separate local test also rejected 14 deliberately altered inputs, including changes to congruences, predecessor shares, polynomial credits and an incident edge. Forty direct Euclidean comparisons and nine integer-power checks exercised the optimized arithmetic. The commands below reproduce the full numerical replay on the unmodified inputs.

### Kernel certificates added on 18 December 2026

The [new proofs](GiugaLean/KernelSystemsProof.lean) check the same twenty rows as the [archived evaluator](GiugaLean/SystemsProof.lean). The original numerical inputs and bounds are unchanged. The two designs together have 3,459,774 Euclidean divisions. The [generator](GiugaLean/generate_kernel_cf.py) sets aside the final quotient in each row and packs the preceding quotients into 246,119 matrices. The [Lean proof](GiugaLean/KernelEuclid.lean) checks each matrix and requires an exact reconstruction of the original numerator and denominator. The [integer replay](tools/check_credits.py) instead follows the divisions from the original pair and does not read the generated matrices.

The [regeneration check](tools/check_generators.py) reconstructs the product and reciprocal numerator for each row and compares the generated Lean files byte for byte. [SystemRegression](GiugaLean/SystemRegression.lean) checks a small example and rejects malformed inputs. See [the full proof guide](PROOF-GUIDE.md#checking-the-mixed-systems) for the conversion to the original row conditions.

## Appendix certificates

**[Appendix A](GiugaLean/APPENDIX-A.md).** Factoring each eligible predecessor reconstructed the assignments independently of the generator’s search. The 1,036 extra sources and 1,078 extra recipients matched. At cutoffs 334,000 and 368,000 the reserves were 17,065,904,161,620 and 204,459,800,493,080. The first 281 and 904 sorted costs matched the packed Lean data exactly. The corresponding maximum omission counts are 280 and 903.

**[Appendix C.1](GiugaLean/APPENDIX-C.md).** A separate program used the Chinese remainder theorem to form 2,592 disjoint progressions and Euler’s criterion to test square residues. It reproduced 61,560 eligible primes outside the five mandatory primes, 36,441 stars, the 390 ordered deductions and the target of 41,995,410,067. For every one of the 5,049,305 admissible positive quotients through one billion, the deductions exceeded the target. The program made 160,680,882 individual center tests. The longest prefix had 390 centers, including the case `j = 225384022`. The smallest margin at the first successful prefix was 362, attained at `j = 149612947`.

## Reproduction

Run the following commands from the **repository root** with Python assertions enabled. Use `python3` in place of `python` if needed. [REPRODUCING.md](REPRODUCING.md) gives the environment setup, alternative commands for individual checks and instructions for obtaining `Giuga.zip`, `Hughes.zip` and `MaxLeanCertL5.lean`.

The first command requires Windows, the .NET Framework 4.x C# compiler and gmpy2. It runs the six original transcript comparisons and both complete C# sweeps.

```sh
python -B round-1/check.py
```

The following commands check the second proof, the polynomial tables and both graph designs. The optional gmpy2 package accelerates the large divisions. The last command repeats the credit calculation without site packages in a standard CPython installation.

```sh
python -B GiugaLean/check_second.py
python -B tools/check_vertex.py
python -B tools/check_tables.py --taylor
python -B tools/check_credits.py
python -B -S tools/check_credits.py
```

The appendix checks use only the Python standard library. Pass the Lean source folder as their sole argument.

```sh
python -B tools/check_allocations.py GiugaLean
python -B tools/check_quotients.py GiugaLean
```

With the upstream inputs in the repository root, compare the source data and repeat the earlier numerical bounds.

```sh
python -B tools/check_sources.py Giuga.zip Hughes.zip
python -B priority-check/check.py Giuga.zip
python -B priority-check/reprice.py Giuga.zip
python -B priority-check/hughes.py MaxLeanCertL5.lean
```

For the formal build and axiom audit, use the pinned Lean environment and run the following from the repository root.

```sh
cd GiugaLean
lake env python3 -B final_replay.py --jobs 2
```
