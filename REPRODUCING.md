# Reproducing the proofs and calculations

## Lean verification

Start at the repository root with Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later on a 64-bit machine. The project pins Lean and mathlib to 4.35.0. Keep the supplied lockfile. The first run downloads the toolchain, dependencies and mathlib cache.

```sh
cd GiugaLean
sha256sum -c SHA256SUMS
python3 -B check_second.py
lake exe cache get
lake env python3 -B compare_proofs.py --jobs 2
```

The checksum command uses GNU coreutils. On a machine with limited memory, choose `--jobs 1`. The [numerical check](GiugaLean/check_second.py) uses the complete checkout and needs no Lean installation. The [comparison driver](GiugaLean/compare_proofs.py) builds both proofs in a fresh directory, checks the second import graph in isolation, and compares the theorem statements and axiom lists. Expect 79 local modules plus one temporary probe. Module order and timing can vary.

Look for `Same elaborated statements` and the confirmation that all ten auxiliary reports match. The [original run](GiugaLean/verification.txt#L126-L161) and the [second comparison](GiugaLean/comparison.txt) record different stages of the work. To rebuild just one development, use one of the following commands in `GiugaLean`.

```sh
lake env python3 -B verify.py --target Bounds --jobs 2
lake env python3 -B verify.py --target SecondBounds --jobs 2
```

The [GitHub workflow](.github/workflows/lean.yml) downloads the cache for the imported mathlib modules, runs regression tests and the comparison driver, and checks the first theorem against the previous transcript. The [project guide](GiugaLean/README.md) explains how to check just one bound. Data regeneration is optional. If regenerating in a copy of this checkout, set `V=../round-1/Giuga-740000/verify_740000.py` from inside `GiugaLean`. The generators overwrite files.

## Original research calculations

Run the remaining commands from the **repository root**. Use Python 3.11 with assertions enabled. Leave `PYTHONOPTIMIZE` unset and omit `-O` and `-OO`. The `-B` flag prevents Python from writing bytecode into the source tree.

### Factor count on any platform

The following two commands use only the Python standard library. The first runs all three stages of the factor-count proof. The second reconstructs the calculation separately.

```sh
python -B round-1/Giuga-8146/verify_refinements.py
python -B round-1/Giuga-8146-audit/audit_8146.py
```

Compare the [primary transcript](round-1/Giuga-8146/expected_refinements.txt) and the [audit transcript](round-1/Giuga-8146-audit/audit_output.txt) with the corresponding outputs. The two programs print different summaries. Both should give 8,135 reference primes, the same four final exponents and the refined size exponents 86,566 and 66,501.

### Largest prime on any platform

```sh
python -B round-1/Giuga-740000/verify_740000.py
```

This [verifier](round-1/Giuga-740000/verify_740000.py) embeds the required data. GitHub may omit the preview of this large file. The standard library suffices, and `gmpy2` speeds up large integer arithmetic. See the [53-line output](round-1/Giuga-740000/expected.txt). The cutoff 740,000 in this output is intentional. The final step appears in the [audit note](round-1/Giuga-740000-audit/review740.md).

For the two separate audit scripts, install `gmpy2==2.3.2` in the current Python environment. Run them in order.

```sh
python -B round-1/Giuga-740000-audit/audit740_crt.py round-1/Giuga-740000
python -B round-1/Giuga-740000-audit/audit740_bounds.py round-1/Giuga-740000
```

Compare the [congruence calculations](round-1/Giuga-740000-audit/crt_checks.txt) and [reciprocal sums](round-1/Giuga-740000-audit/bounds_checks.txt).

### Full first-round replay on Windows

The original environment used 64-bit Windows, Python 3.11, `gmpy2==2.3.2` and the 64-bit .NET Framework 4.x C# compiler, `%WINDIR%\Microsoft.NET\Framework64\v4.0.30319\csc.exe`. With these installed, run

```powershell
python -B round-1/check.py
```

Alternatively, if you use uv, the following command provisions the Python dependency. The compiler is still required.

```powershell
uv run --no-project --python 3.11 --with gmpy2==2.3.2 python -B round-1/check.py
```

The [driver](round-1/check.py) compares the recorded transcripts, then [compiles the C# source in a temporary directory](round-1/GiugaQuadratic/run_checked.py) and runs both complete sweeps. The original source reports 1,584 interval primes. The [separate Python analysis](round-1/GiugaQuadratic-audit/review_quadratic.md) uses a sharper ceiling to reach 1,587. The original [sweep output](round-1/GiugaQuadratic/output.txt) and [separate output](round-1/GiugaQuadratic-audit/independent_output.txt) document the distinction.

On other systems you can run the Python cross-check alone. It independently counts surviving parameters and inspects the closest cases. It does not replace the two complete C# sweeps.

```sh
python -B round-1/GiugaQuadratic-audit/quadratic_check.py
```

## Separate comparison with earlier work

[This packet](priority-check/README.md) is outside the first-round driver. It checks which restrictions a specific prime set passes and where it fails. Its local portion uses only Python 3.11 and the bundled data.

```sh
python -B priority-check/check.py
```

For all comparison rows, place two unchanged external files at the repository root. Download [Giuga.zip from the authors’ Zenodo record](https://doi.org/10.5281/zenodo.24840798) and [MaxLeanCertL5.lean from Hughes’s pinned revision](https://raw.githubusercontent.com/mathdiscoveries/giuga-conjecture-counterexample/a09f71155ebfe10277546ddc91e1b755fe3afd24/Giuga/MaxLeanCertL5.lean). The scripts use the files as data. The expected SHA-256 for the Lean input is `640adca0499c9e7970223143c3a03246673bb61d3e95fc1b7fd5198cc2ff7fad`. The expected SHA-256 for the ZIP is `4cb4cdd9e6f14d46bffee10a63f8b5a8e45228c61bdac943a301aa8d3a1b4e88`.

```sh
python -B priority-check/check.py Giuga.zip
python -B priority-check/reprice.py Giuga.zip
python -B priority-check/hughes.py MaxLeanCertL5.lean
```

Read the corresponding [example](priority-check/check-output.txt), [bound comparison](priority-check/repricing-output.txt) and [count comparison](priority-check/hughes-output.txt) outputs. The local-only command explicitly skips the external tables. The last command decodes data from a Lean source file without running Lean.

## Integrity and interpretation

The [root checksum list](SHA256SUMS.txt) covers all 39 files in `round-1` and `priority-check`. The [first-round manifest](round-1/SHA256SUMS.txt) is relative to `round-1`. The [Lean manifest](GiugaLean/SHA256SUMS) is relative to `GiugaLean`. Git preserves file bytes so that hash checks on the audited C# source agree across platforms.

Matching output checks the arithmetic for specified inputs. Review of the deductions from those inputs is a separate task. See the [proof guide](PROOF-GUIDE.md) and [sources](SOURCES.md).
