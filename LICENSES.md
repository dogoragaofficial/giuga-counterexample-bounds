# Licenses, sources and changes

This repository combines material with different terms. No project-wide license is granted here. The notices below identify the source and scope of each existing license. They do not change the original terms or extend them to unrelated work.

## Tyler B. Hughes · Apache License 2.0

Tyler B. Hughes, [*How many prime factors could a counterexample to Giuga’s conjecture have?*](https://mathdiscoveries.org/results/giuga), [source revision a09f711](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/tree/a09f71155ebfe10277546ddc91e1b755fe3afd24).

- [Giuga.lean](GiugaLean/Giuga.lean) and the twelve [Giuga modules](GiugaLean/Giuga/) reproduce the corresponding files at that revision without changes. Their copyright and author notices are retained.
- [Prefix.lean](GiugaLean/Prefix.lean#L1-L10) identifies the adaptation of Hughes’s [MaxLean.lean](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/blob/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLean.lean). It keeps the case split and four branches, derives the required small factors and omits the former fifth branch and numerical conclusions. The namespace changed.
- The [Apache 2.0 text](GiugaLean/LICENSE) matches the upstream license. There is no separate NOTICE file in the pinned upstream tree.
- The historical comparison reads Hughes’s fifth certificate directly from the upstream revision. The comparison instructions link to that file.

## José María Grau Ribas and Raúl Sánchez Galán · CC BY 4.0

[*Lean proofs and computational certificates for “Size and counting bounds for Giuga’s primality conjecture”*](https://doi.org/10.5281/zenodo.24840798), version 1.0.0, [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

The [Python verifier](round-1/Giuga-740000/verify_740000.py) embeds four unchanged files from the `Giuga_MathComp/supplement/digits/` directory of the authors’ archive.

| Original input | Transformation in the Lean project |
| --- | --- |
| `polynomial_00.hex` and `size_rebalanced_01.hex` | [Heights.lean](GiugaLean/Heights.lean) represents the signed coefficients as integer expressions and includes additional witnesses. |
| `rules_00.txt` and `rules_01.txt` | [Tables.lean](GiugaLean/Tables.lean) uses packed integers. [The conversion](GiugaLean/generate_tables.py#L41-L50) disables triggers above 740,000, discards rows with no remaining trigger and clears unused fields. |

The upstream license applies to the identified data, including their use in these transformations. The [source comparison](REPRODUCING.md#comparing-the-original-sources) checks the embedded bytes. The [table comparison](tools/check_tables.py) checks the converted values.

## Manuscript and other material

The credits above do not grant an additional license for the manuscript, project-specific code or other material. Preserve the relevant source credits and notices when redistributing material under its existing license. For a use that requires additional permission, obtain it from the applicable rights holder. Citations, comparisons and formal checks do not imply endorsement by any cited contributor.
