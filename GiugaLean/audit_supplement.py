"""Rebuild the local Lean supplement and compare every reported assumption.

Run inside GiugaLean with lake env python3 -B audit_supplement.py.
Use --report FILE only to inspect a previously captured transcript.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

from compare_proofs import STANDARD, REMOVED, baseline, reports

ROOT = Path(__file__).resolve().parent
BEGIN, END = "GIUGA_SUPPLEMENT_BEGIN", "GIUGA_SUPPLEMENT_END"
OLD = "Giuga.Second.prime"
NEW = ("Giuga.Strengthened.prime", "Giuga.Strengthened.counterexample_bounds",
       "Giuga.Strengthened.classical_bounds")
PURE = {
    "Giuga.Second.count",
    "Giuga.Systems.Kernel.checkedSmall", "Giuga.Systems.Kernel.checkedHigh",
    *("Giuga.Strengthened." + s for s in (
        "coprime0", "coprime1", "tests0", "tests1", "small_order", "high_order", "small_alloc",
        "high_alloc", "Fund.small_credits", "Fund.high_credits",
        "Poly.small₀", "Poly.small₁", "Poly.high₀", "Poly.high₁",
        "smallVertices", "highVertices", "small_edges", "high_edges", "small_budget", "high_budget")),
    *("Giuga.AppendixA." + s for s in (
        "initial", "tail_ceiling", "original_budget", "approximation", "crt", "lam_eq",
        "checked8146", "checked8266", "products8146", "products8266")),
    *("Giuga.AppendixC." + s for s in ("power_sum_1587", "quotient", "cube_of_exclusion")),
}


def check(log):
    if any(w in log for w in ("sorryAx", "uses `sorry`", "[FAIL]", "error:")):
        raise ValueError("incomplete or failed proof in transcript")
    if any(log.splitlines().count(k) != 1 for k in (BEGIN, END)):
        raise ValueError("absent or ambiguous audit markers")
    data = reports(log.split(BEGIN)[1].split(END)[0], (OLD, *NEW, *sorted(PURE)))
    old = baseline((ROOT / "verification.txt").read_text(encoding="utf-8"))[1] - REMOVED
    # Keep the archived assumptions exact. The three strengthened statements
    # must each have just the standard axioms, including the prime bound alone.
    expected = {OLD: old, **{k: STANDARD for k in NEW}}
    for k, target in expected.items():
        if data[k] != target:
            raise ValueError(f"{k} differs by {sorted(data[k] ^ target)}")
    for k in PURE:
        if not data[k] <= STANDARD:
            raise ValueError(f"{k} has additional axioms {sorted(data[k] - STANDARD)}")
    print(f"Matched {len(data)} assumption reports.")
    print(f"Compiled checks for the prime bound: {len(old - STANDARD)} archived, "
          f"{len(data[NEW[0]] - STANDARD)} revised.")
    print("The 1,587 interval theorem uses only standard axioms.")
    print("FinalAudit checks that the intermediate budget and sieve hypotheses are discharged.")


def fresh():
    env = dict(os.environ, PYTHONUTF8="1", PYTHONUNBUFFERED="1")
    roots = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    mods = [p.relative_to(ROOT).with_suffix(".olean") for p in
            [*ROOT.glob("*.lean"), *(ROOT / "Giuga").glob("*.lean")]]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in roots if not any((p / m).is_file() for m in mods))
    lines = []
    with subprocess.Popen([sys.executable, "-B", "verify.py", "--target", "SupplementAudit",
                           "--jobs", "1"], env=env, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8") as p:
        for line in p.stdout:
            print(line, end="", flush=True)
            lines.append(line)
        if p.wait():
            raise ValueError("Lean build failed")
    text = "".join(lines)
    built = re.findall(r"^\[OK\] ([^ ]+)\.lean \(", text, re.M)
    needed = {"SupplementAudit", "StrengthenedBounds", "StrengthenedGraph", "KernelLedger",
              "KernelSystemsProof", "KernelBlack", "KernelCF", "KernelSystemNumbers",
              "KernelBlocksSmall", "KernelBlocksHigh", "KernelOrder", "KernelPairs",
              "KernelAllocation", "KernelExtra", "KernelVertices", "KernelPoly", "KernelFund", "AppendixAPrefix", "AppendixA", "AppendixABase",
              "AppendixACF", "AppendixAData", "AppendixAProducts", "AppendixC",
              "AppendixCCount", "AppendixCStars", "AppendixCQuotient", "SecondBounds"}
    # The kernel certificates can be split into arbitrarily many source
    # modules. A newly generated part must also be reached by this rebuild.
    needed.update(path.stem for path in ROOT.glob("Kernel*.lean"))
    if len(set(built)) != len(built) or not needed <= set(built) or not re.search(
            rf"(?m)^Checked {len(built)} source modules in [0-9.]+ seconds\.\s*\Z", text):
        raise ValueError("incomplete rebuild")
    return text


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", type=Path, help="audit an existing log without rebuilding")
    opts = ap.parse_args()
    check(opts.report.read_text(encoding="utf-8") if opts.report else fresh())
