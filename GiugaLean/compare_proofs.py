"""Compare both Giuga proofs from GiugaLean: lake env python3 compare_proofs.py --jobs 2

Requires the same Lean and mathlib cache as verify.py. Use --jobs 1 for less RAM.
Build shared sources once in a fresh tree. Check both headline types in Lean.
Both counts use only the three standard axioms. The second prime and combined
proofs must use exactly the original 24 native checks minus two pool and two polynomial checks.
The two proofs can share lemmas but the second excludes the first headline modules.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FIRST = ("Giuga.power_sum_8146", "Giuga.power_sum_740189", "Giuga.counterexample_bounds")
SECOND = ("Giuga.Second.count", "Giuga.Second.prime", "Giuga.Second.counterexample_bounds")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
KERNEL_ONLY = {
    "Giuga.Second." + name for name in (
        "smallPool", "highPool", "noRoot0", "noRoot1", "classical_iff", "max_iff",
        "wideWindow", "many_large_factors", "noncore_prime",
    )
}
REMOVED = {
    "Giuga.Heights.noRoot0._native.native_decide.ax_1_1",
    "Giuga.Heights.noRoot1._native.native_decide.ax_1_1",
    "Giuga.Graph.Small.pool_eq._native.native_decide.ax_1_1",
    "Giuga.Graph.High.pool_eq._native.native_decide.ax_1_1",
}
# SHA-256 of the sorted 27 names, joined with LF (no final LF), from 89c5754.
# Pin names, not formatting, order, timings or merely the number of axioms.
PRIME_DIGEST = "12da69818f1fcddf572eae75c82f0e295795289cc6d6112d30efdef1e5fa8f78"

# Inspect Lean's actual transitive environment in a separate process. The joint
# comparison necessarily sees both proofs, so it cannot establish separation.
PROBE = """import SecondBounds
import Lean.Elab.Command

run_cmd do
  let env ← Lean.getEnv
  let modules := env.header.moduleNames
  unless modules.contains `SecondBounds do
    throwError "missing SecondBounds import"
  for m in [`Bounds, `FactorCount, `LargestPrime, `CompareProofs,
            `Decompose, `FromPowerSum, `NoRoots, `Other, `PrimeBridge, `Recurrence] do
    if modules.contains m then
      throwError "forbidden transitive import in SecondBounds: {m}"
  for n in [`Giuga.counterexample_bounds, `Giuga.power_sum_8146, `Giuga.power_sum_740189,
            `Giuga.giuga_8146_primes, `Giuga.giuga_740189_prime, `Giuga.product_above_740000] do
    if env.contains n then
      throwError "first-proof declaration in SecondBounds: {n}"
  for n in [`Giuga.Second.count, `Giuga.Second.prime, `Giuga.Second.counterexample_bounds] do
    unless (env.find? n).any (fun c => c matches .thmInfo _) do
      throwError "expected a theorem in the isolated second proof: {n}"
  Lean.logInfo "GIUGA_SECOND_ISOLATED"

#print axioms Giuga.Second.counterexample_bounds
run_cmd Lean.logInfo "GIUGA_SECOND_END"
"""

REPORT = re.compile(
    r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\[\]]+)\]|does not depend on any axioms)"
)


def reports(text: str, expected: tuple[str, ...]) -> dict[str, set[str]]:
    """Parse a delimited evidence block, rejecting partial or duplicate output."""
    found = {}
    pos = 0
    for m in REPORT.finditer(text):
        name, raw = m.groups()
        if text[pos:m.start()].strip() or name not in expected or name in found:
            raise ValueError(f"unexpected or duplicate report near {name}")
        names = [x.strip() for x in raw.split(",")] if raw is not None else []
        if len(set(names)) != len(names) or any(not re.fullmatch(r"[\w.]+", x) for x in names):
            raise ValueError(f"malformed axiom list for {name}")
        found[name] = set(names)
        pos = m.end()
    if text[pos:].strip() or set(found) != set(expected):
        raise ValueError(f"incomplete or unexpected evidence; missing {sorted(set(expected) - found.keys())}")
    return found


def baseline(log: str) -> tuple[set[str], set[str], set[str]]:
    # Use the final Bounds block only. Earlier modules also print individual reports.
    anchor = "theorem Giuga.counterexample_bounds :"
    if log.count(anchor) != 1:
        raise ValueError("missing or ambiguous first theorem in verification.txt")
    tail = log.split(anchor)[1]
    end = re.search(r"(?m)^Checked 64 source modules in [0-9.]+ seconds\.\s*\Z", tail)
    if not end:
        raise ValueError("missing original build completion")
    start = re.search(r"(?m)^'Giuga\.power_sum_(?:8146|740189)' ", tail)
    if not start:
        raise ValueError("missing original component reports")
    ref = reports(tail[start.start():end.start()], FIRST[:2])
    count, prime = ref[FIRST[0]], ref[FIRST[1]]
    digest = hashlib.sha256("\n".join(sorted(prime)).encode()).hexdigest()
    if count != STANDARD or digest != PRIME_DIGEST or not REMOVED <= prime:
        raise ValueError("original axiom sets do not match revision 89c5754")
    return count, prime, count | prime


def compare(log: str, ref: tuple[set[str], ...]) -> None:
    built = re.findall(r"(?m)^\[OK\] (\S+)\.lean \(\d+\.\d+ s\)$", log)
    if len(built) != len(re.findall(r"(?m)^\[OK\]", log)):
        raise ValueError("malformed build record")
    required = {"FactorCount", "LargestPrime", "Bounds", "SecondBounds",
                "CompareSecondOnly", "CompareProofs"}
    if not required.issubset(built) or len(set(built)) != len(built):
        raise ValueError(f"missing or duplicate builds; missing {sorted(required - set(built))}")
    if len(re.findall(r"(?m)^Checked ", log)) != 1 or not re.search(
            rf"(?m)^Checked {len(built)} source modules in \d+\.\d+ seconds\.\s*\Z", log):
        raise ValueError("missing or inconsistent build completion")
    if "sorryAx" in log or "uses `sorry`" in log or "[FAIL]" in log:
        raise ValueError("incomplete proof or failed build")
    compare_evidence(log, ref)


def compare_evidence(log: str, ref: tuple[set[str], ...]) -> None:
    """Check Lean's delimited reports. The caller checks the build itself."""
    begin, end, isolated = "GIUGA_COMPARISON_BEGIN", "GIUGA_COMPARISON_END", "GIUGA_SECOND_ISOLATED"
    stop = "GIUGA_SECOND_END"
    for marker in (begin, end, isolated, stop):
        if log.splitlines().count(marker) != 1:
            raise ValueError(f"missing or repeated Lean evidence: {marker}")
    result = reports(log[log.index(begin) + len(begin):log.index(end)], FIRST + SECOND)
    separate = reports(log[log.index(isolated) + len(isolated):log.index(stop)], SECOND[2:])
    if separate[SECOND[2]] != result[SECOND[2]]:
        raise ValueError("isolated and joint axiom reports differ")
    # Check exact sets, even if a substitution would preserve the total count.
    # The second proof checks the pool equalities and polynomial arguments in the kernel.
    expected = {name: original - REMOVED for name, original in zip(SECOND, ref, strict=True)}
    for old, new, original in zip(FIRST, SECOND, ref, strict=True):
        if result[old] != original:
            raise ValueError(f"{old} no longer matches the recorded assumptions")
        if result[new] != expected[new]:
            raise ValueError(f"{new} axiom mismatch: extra {sorted(result[new] - expected[new])}, "
                             f"missing {sorted(expected[new] - result[new])}")
    # Also check the isolated report and any auxiliary second-proof results.
    for m in REPORT.finditer(log):
        name = m.group(1)
        if name.startswith("Giuga.Second."):
            actual = reports(m.group(), (name,))[name]
            if name in expected and actual != expected[name]:
                raise ValueError(f"inconsistent repeated report for {name}")
            ceiling = STANDARD if name in KERNEL_ONLY else expected[SECOND[2]]
            extra = actual - ceiling
            if extra:
                raise ValueError(f"{name} has additional axioms: {sorted(extra)}")
    for old, new in zip(FIRST, SECOND, strict=True):
        print(f"[OK] {old} vs {new}: exact axiom sets, "
              f"{len(result[old] - STANDARD)} vs {len(result[new] - STANDARD)} native checks")
    print("[OK] Same elaborated statements. SecondBounds excludes the first headline modules.")


def check_auxiliary(log: str, ref: tuple[set[str], ...]) -> None:
    """Require each advertised auxiliary report, including both new corollaries."""
    classical = "Giuga.Second.classical_bounds"
    required = KERNEL_ONLY | {classical}
    seen = set()
    for m in REPORT.finditer(log):
        name = m.group(1)
        if name in required:
            actual = reports(m.group(), (name,))[name]
            if name in seen:
                raise ValueError(f"duplicate auxiliary report for {name}")
            if name == classical:
                if actual != ref[2] - REMOVED:
                    raise ValueError("the residue-ring formulation has different assumptions")
            elif not actual <= STANDARD:
                raise ValueError(f"additional assumptions for {name}")
            seen.add(name)
    if seen != required:
        raise ValueError(f"missing auxiliary reports: {sorted(required - seen)}")
    print(f"[OK] All {len(seen)} auxiliary reports match their trust requirements.")


def build(jobs: int) -> str:
    sources = [*ROOT.glob("*.lean"), *(ROOT / "Giuga").glob("*.lean")]
    with tempfile.TemporaryDirectory(prefix=".compare-", dir=ROOT) as folder:
        work = Path(folder)
        (work / "Giuga").mkdir()
        for p in [*sources, ROOT / "verify.py", ROOT / "lean-toolchain"]:
            shutil.copyfile(p, work / p.relative_to(ROOT))
        with (work / "CompareSecondOnly.lean").open("x", encoding="utf-8") as f:
            f.write(PROBE)
        # lake env may contain stale local build objects. Keep dependency roots
        # only and make relative paths absolute before changing directories.
        env = dict(os.environ, PYTHONUTF8="1", PYTHONUNBUFFERED="1")
        paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        objects = [p.relative_to(ROOT).with_suffix(".olean") for p in sources]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths
                                          if not any((p / obj).is_file() for obj in objects))
        cmd = [sys.executable, "-B", "verify.py", "--target", "CompareProofs,CompareSecondOnly",
               "--jobs", str(jobs)]
        lines = []
        with subprocess.Popen(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8") as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                lines.append(line)
            if proc.wait():
                raise ValueError(f"verify.py exited with status {proc.returncode}")
        return "".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    ref = baseline((ROOT / "verification.txt").read_text(encoding="utf-8"))
    if not (ROOT / "SecondBounds.lean").is_file():
        raise ValueError("missing SecondBounds.lean")
    log = build(args.jobs)
    compare(log, ref)
    check_auxiliary(log, ref)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"[FAIL] {exc}")
