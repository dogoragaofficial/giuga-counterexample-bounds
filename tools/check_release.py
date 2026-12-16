#!/usr/bin/env python3
"""Compare local files with the Giuga verification snapshot, without Git or a network.

The two SHA-256 manifests and the workflow are pinned from commit 4701e7c.
This only checks file identity. It neither runs Lean nor authenticates this
script. Obtain the script from a trusted copy of the repository.
"""

import argparse
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
REVISION = "4701e7c39ff330b94535b0a96b0bc94034a51969"
MANIFESTS = {
    "GiugaLean/SHA256SUMS": "fe81d37b7f4d702eccedd9859e5d50253a2bf8d9f108483c8a57469a3dce9301",
    "SHA256SUMS.txt": "6ae95fceaa7be862ea82fcb302a2eab90732f50f5e962bff689e07f3c35a40e3",
}
WORKFLOW = ".github/workflows/lean.yml"
WORKFLOW_HASH = "ea9728a189e69c304778786d1d97804b94cf228416b9dc6a7e246e5ef5d317cd"


def matches(data, digest):
    return hashlib.sha256(data).hexdigest() == digest


def eol_match(data, digest):
    # The snapshot has LF text, CRLF text and six scripts with only the
    # final newline in CRLF form. Require a match to the original hash.
    lf = data.replace(b"\r\n", b"\n")
    if b"\r" in lf:
        return False
    if matches(lf, digest) or matches(lf.replace(b"\n", b"\r\n"), digest):
        return True
    return lf.endswith(b"\n") and matches(lf[:-1] + b"\r\n", digest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-eol", action="store_true",
                        help="allow only LF/CRLF differences in text, reported separately")
    args = parser.parse_args()
    errors = []
    converted = []

    def check(name, digest):
        path = ROOT / name
        try:
            data = path.read_bytes()
        except OSError as exc:
            errors.append(f"{name} ({exc.strerror})")
            return None
        if matches(data, digest):
            return data
        if path.suffix != ".pdf" and eol_match(data, digest):
            converted.append(name)
            return data
        errors.append(f"{name} (SHA-256 mismatch)")
        return None

    print(f"Reference revision {REVISION}")
    print("File comparison only. No Lean build or numerical replay is performed.")
    check(WORKFLOW, WORKFLOW_HASH)
    entries = {}
    for manifest, digest in MANIFESTS.items():
        # Never use paths from a manifest until its pinned digest is checked.
        data = check(manifest, digest)
        if data is None:
            continue
        for line in data.decode("utf-8").splitlines():
            expected, name = line.split("  ", 1)
            entries[(Path(manifest).parent / name).as_posix()] = expected
    for name, digest in entries.items():
        check(name, digest)

    # Match the source discovery in GiugaLean/compare_proofs.py. Downloaded
    # dependencies and temporary build products are outside these directories.
    lean = ROOT / "GiugaLean"
    if any(name.endswith(".lean") for name in entries):
        for folder in (lean, lean / "Giuga"):
            for path in folder.glob("*.lean"):
                name = path.relative_to(ROOT).as_posix()
                if name not in entries:
                    errors.append(f"{name} (unexpected Lean source)")

    if converted:
        print(f"Line endings differ in {len(converted)} text file(s).")
        for name in converted[:5]:
            print(f"  {name}")
        if len(converted) > 5:
            print(f"  ... plus {len(converted) - 5} more")
        print("Use an unchanged checkout or re-extract the original archive before replay.")
    if errors:
        for error in errors:
            print(f"FAIL  {error}", file=sys.stderr)
        return 1
    if converted and not args.allow_eol:
        print("FAIL  Exact bytes required. Use --allow-eol for a text comparison only.")
        return 1

    total = len(entries) + len(MANIFESTS) + 1
    modules = sum(name.endswith(".lean") for name in entries)
    method = "except for the reported line endings" if converted else "byte for byte"
    print(f"PASS  All {total} files match {method}, including {modules} Lean sources.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
