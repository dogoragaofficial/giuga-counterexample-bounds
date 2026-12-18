# Reproducing the proofs and calculations

## Quick checks for the paper edition

Run these commands from the **current repository root**, using Python 3.11 with assertions enabled. On systems where Python 3 is named `python3`, substitute that command. These tools read files without changing them. They are separate from the [original proof archive](https://github.com/dogoragaofficial/giuga-counterexample-bounds/archive/4701e7c39ff330b94535b0a96b0bc94034a51969.zip), which predates the paper.

```sh
python -B tools/check_release.py
python -B tools/check_vertex.py
python -B tools/check_tables.py --taylor
```

- **File identity.** [check_release.py](tools/check_release.py) verifies the two pinned manifests, their 141 entries, and the Lean workflow. It includes the original 79 Lean sources and checks every file listed in [the release manifest](RELEASE.sha256). In a Git checkout it also compares the tracked paths. The manifest excludes itself. For authenticity, start from a trusted copy or a specific commit. It works offline, even from a ZIP or shallow clone. It checks bytes only. The [passing build](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379) belongs to [the proof commit](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969).
- **One worked vertex.** [check_vertex.py](tools/check_vertex.py) decodes vertex 103 and the edge joining it to 17 from the small graph. It verifies the rounding and the exact payment in [Appendix B.2](paper/README.md#walkthrough).
- **Two rule tables.** [check_tables.py](tools/check_tables.py) compares 22 signed coefficients and 49,230 retained rows, checks the prime bases and verifies the active predecessor conditions. With `--taylor` it also checks 232,766 divisibilities by binomial expansion. Installing `gmpy2` speeds up this step. The script omits logarithm bounds, graph payments and the Lean replay.

If file hashes differ, `python -B tools/check_release.py --allow-eol` distinguishes supported line-ending changes from other changes. This option is diagnostic. Re-extract the original bytes before running a full replay. The project keeps LF, CRLF and mixed files, and some verifiers check their inputs byte for byte. For transcript comparisons, decode UTF-8 with optional BOM and compare lines. In particular, `priority-check/hughes-output.txt` starts with a UTF-8 BOM.

For a shallow clone, fetch just the verified commit by tag. Fetching the tag leaves the working tree in place.

```sh
git fetch --depth=1 origin tag lean-verified-4701e7c
git rev-parse lean-verified-4701e7c
git diff --exit-code lean-verified-4701e7c HEAD -- GiugaLean round-1 priority-check .github/workflows/lean.yml SHA256SUMS.txt
```

The tag should resolve to `4701e7c39ff330b94535b0a96b0bc94034a51969`. An empty diff means those paths are identical in the two commits. For local uncommitted changes, use the file comparison above.

## Comparing the original sources

Download [Giuga.zip from Zenodo](https://zenodo.org/records/24840798/files/Giuga.zip?download=1) and the [pinned Hughes ZIP](https://github.com/mathdiscoveries/giuga-conjecture-counterexample/archive/a09f71155ebfe10277546ddc91e1b755fe3afd24.zip). Keep both zipped. Save the latter as `Hughes.zip` for this example, or use its downloaded path.

```sh
python -B tools/check_sources.py Giuga.zip Hughes.zip
```

The [source comparison](tools/check_sources.py) checks the archive digest for Zenodo and compares the four embedded data files, 13 unchanged Hughes files and the Apache license with the upstream archives. It also checks the digest of the fifth certificate used in the historical comparison. It does not execute either archive or check the adapted `Prefix.lean`. [License and modification notes](LICENSES.md) identify the original works.

## Separate numerical checks

Run the following from the repository root. See [Numerical replay](NUMERICAL-REPLAY.md) for what each one measures and the distinct roles of the Python and C# programs. The quotient scan is exhaustive and can take several minutes.

```sh
python3 -B tools/check_allocations.py GiugaLean
python3 -B tools/check_credits.py
python3 -B tools/check_quotients.py GiugaLean
```

## Lean verification

Start at the repository root with Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later on a 64-bit machine. The project pins Lean and mathlib to 4.35.0. Keep the supplied lockfile. The first run downloads the toolchain, dependencies and mathlib cache.

```sh
cd GiugaLean
sha256sum -c SHA256SUMS
python3 -B check_second.py
lake exe cache get
python3 -B test_final_replay.py
python3 -B test_final_checks.py
lake env python3 -B final_replay.py --jobs 2 --save ../full-replay.log
python3 -B final_replay.py --report ../full-replay.log
```

Use GNU coreutils for the checksum command. Choose `--jobs 1` if memory is limited. The [replay driver](GiugaLean/final_replay.py) takes a fingerprint of all project sources and the verification inputs, copies them to a temporary directory, filters previous project objects from the Lean search path and builds every module, including a separate probe for the second proof. It compares the archived proofs, checks [the strengthened proof](GiugaLean/SupplementAudit.lean) and audits [the complete conclusions](GiugaLean/FinalAudit.lean). A successful run ends with the number of modules and confirmation of the isolation probe.

The log path must be new. The last command checks a saved transcript against the current files without running Lean. This detects a stale transcript but cannot authenticate its origin. To reproduce the proof, run the build itself. The [full workflow](.github/workflows/full-verification.yml) also runs the independent arithmetic checks.

For a short inspection of the supplied assumption reports, without recompilation, run

```sh
python3 -B audit_supplement.py --report supplement-audit.txt
python3 -B final_checks.py final-audit.txt
```

### Checking just the two main bounds

For the current proof of both main bounds, inspect `Giuga.Strengthened.counterexample_bounds` and its classical version in [StrengthenedBounds.lean](GiugaLean/StrengthenedBounds.lean). From the configured `GiugaLean` directory, the following rebuild checks the theorem types against the archived versions and prints their transitive assumptions.

```sh
lake env python3 -B audit_supplement.py
```

Look for zero compiled checks in the revised proof. The older assumption lists are printed for comparison. [The proof guide](PROOF-GUIDE.md#checking-the-mixed-systems) describes how the kernel verifies the mixed systems. To regenerate only the continued-fraction files and compare them in memory without changing the checkout, run `python3 -B generate_kernel_cf.py --systems --check` from `GiugaLean`.

### Archived proofs only

The [original run](GiugaLean/verification.txt#L126-L161) and the [second comparison](GiugaLean/comparison.txt) record earlier stages. Use `lake env python3 -B compare_proofs.py --jobs 2` for those two proofs alone. To rebuild just one development, use one of the following commands in `GiugaLean`.

```sh
lake env python3 -B verify.py --target Bounds --jobs 2
lake env python3 -B verify.py --target SecondBounds --jobs 2
```

The [GitHub workflow](.github/workflows/lean.yml) downloads the cache for the imported mathlib modules, runs regression tests and the comparison driver, and checks the first theorem against the previous transcript. The [project guide](GiugaLean/README.md) explains how to check just one bound. Data regeneration is optional. If regenerating in a copy of this checkout, set `V=../round-1/Giuga-740000/verify_740000.py` from inside `GiugaLean`. The generators overwrite files.

## Regenerate supplementary certificates

The full Lean build uses the committed inputs. To reproduce the supplementary files from the earlier data in an isolated temporary directory, run the following command at the repository root with Python 3.11 or later. It compares all generated sources byte for byte without overwriting the checkout.

```sh
python3 -B tools/check_generators.py
```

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
