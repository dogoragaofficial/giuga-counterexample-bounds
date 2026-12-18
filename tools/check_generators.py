"""Recreate supplementary certificates in a fresh directory, without modifying a checkout.

Run with Python 3.11 or later from any directory. For editing only: the Lean
build reads the delivered certificates and does not execute the generators.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "GiugaLean"
JOBS = [
    ("system_numbers", [], ["KernelSystemNumbers"]),
    ("kernel_cf", ["--systems"], ["KernelCF", *("KernelCF"+tag+str(i)
                                             for tag in ("Small", "High") for i in range(10))]),
    ("appendix_a", [".."], ["AppendixACF"]),
    ("ranges", [".."], ["AppendixAData"]),
    ("enlarged", [], ["AppendixAEnlargedData"]),
    ("appendix_c", ["."], ["AppendixCStars"]),
    ("scan", [], ["AppendixCScanData"]),
    ("packing", [], ["AppendixCSieveData", *("AppendixCPacking"+a for a in "ABCD")]),
    ("ledger", ["."], ["KernelBlocksSmall", "KernelBlocksHigh", "KernelLedger"]),
    ("vertices", [], [stem+side for side in ("Small","High") for stem in ("VertexAccess","KernelVertices")] +
                     ["VertexRows"+side+part for side in ("Small","High") for part in ("0","1","34","84")]),
    ("poly_credit", [], ["KernelPolyIndex", "KernelPoly", *("KernelPolyBlocks"+str(i) for i in range(9))]),
    ("fund_credit", [], ["KernelFundIndex", "KernelFund"] +
                       ["KernelFund"+side+str(i) for side in ("Small","High") for i in range(12)]),
    ("extra", [], ["KernelExtra", *("KernelExtra"+a+b for a in "01" for b in "ABCDE")]),
]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    targets = {name + ".lean" for _, _, files in JOBS for name in files}
    with tempfile.TemporaryDirectory(prefix="giuga-data-") as directory:
        root = Path(directory)
        work = root / "GiugaLean"
        work.mkdir()
        (root / "tools").mkdir()
        for source in ("check_credits.py", "check_tables.py"):
            shutil.copyfile(ROOT / "tools" / source, root / "tools" / source)
        shutil.copytree(ROOT / "round-1" / "Giuga-8146", root / "round-1" / "Giuga-8146")
        for path in LEAN.iterdir():
            if path.suffix in (".lean", ".py") and path.name not in targets:
                shutil.copyfile(path, work / path.name)
        for job, args, files in JOBS:
            p = subprocess.run([sys.executable, "-B", "-X", "utf8", f"generate_{job}.py", *args],
                               cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               encoding="utf-8")
            if p.returncode:
                raise RuntimeError(f"generate_{job}.py failed\n{p.stdout[-2000:]}")
            for name in files:
                rel = name + ".lean"
                if (work / rel).read_bytes() != (LEAN / rel).read_bytes():
                    raise ValueError(f"{rel} changed in regeneration")
            print(f"Matched {len(files)} outputs from generate_{job}.py", flush=True)
        for rel in targets:
            if (work / rel).read_bytes() != (LEAN / rel).read_bytes():
                raise ValueError(f"{rel} changed after a later generator")
    print(f"Matched all {len(targets)} generated Lean files byte for byte.")


if __name__ == "__main__":
    main()
