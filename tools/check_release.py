#!/usr/bin/env python3
"""Check the archived Giuga inputs and every file listed in RELEASE.sha256.

Run python3 -B tools/check_release.py from the repository root. In a Git
checkout the release list must match the index exactly. An extracted ZIP
needs no Git installation. Both modes check the full Lean source inventory.
Checksums establish file identity, not mathematical validity or authorship.
Use a trusted copy of this script and the release manifest.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REVISION = "4701e7c39ff330b94535b0a96b0bc94034a51969"
MANIFESTS = {
    "GiugaLean/SHA256SUMS": "fe81d37b7f4d702eccedd9859e5d50253a2bf8d9f108483c8a57469a3dce9301",
    "SHA256SUMS.txt": "6ae95fceaa7be862ea82fcb302a2eab90732f50f5e962bff689e07f3c35a40e3",
}
WORKFLOW = ".github/workflows/lean.yml"
WORKFLOW_HASH = "ea9728a189e69c304778786d1d97804b94cf228416b9dc6a7e246e5ef5d317cd"
RELEASE = "RELEASE.sha256"
MODULE = re.compile(r"GiugaLean/(?:Giuga/)?[A-Za-z][A-Za-z0-9_]*\.lean")
DEVICE = re.compile(r"(?:con|prn|aux|nul|com[0-9]|lpt[0-9])(?:\..*)?", re.I)


def matches(data, digest):
    return hashlib.sha256(data).hexdigest() == digest


def eol_match(data, digest):
    # The archive has LF, CRLF and six files with a final CRLF only.
    lf = data.replace(b"\r\n", b"\n")
    if b"\r" in lf:
        return False
    if matches(lf, digest) or matches(lf.replace(b"\n", b"\r\n"), digest):
        return True
    return lf.endswith(b"\n") and matches(lf[:-1] + b"\r\n", digest)


def safe_name(name):
    """Use one unambiguous relative spelling on both Windows and POSIX."""
    for part in name.split("/"):
        if (not re.fullmatch(r"[a-zA-Z0-9._-]+", part) or part.endswith(".")
                or part.casefold() == ".git" or DEVICE.fullmatch(part)):
            raise ValueError(f"unsafe manifest path {name!r}")
    return name


def unlinked(path):
    info = path.lstat()
    if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
        raise ValueError(f"linked project path {path.relative_to(ROOT)}")
    return info


def read(name):
    path = ROOT
    for part in safe_name(name).split("/"):
        path = path / part
        info = unlinked(path)
    if not stat.S_ISREG(info.st_mode) or not path.resolve(strict=True).is_relative_to(ROOT):
        raise ValueError(f"expected a regular project file: {name}")
    return path.read_bytes()


def parse(data, label):
    result = {}
    seen = set()
    for number, line in enumerate(data.decode("utf-8").splitlines(), 1):
        m = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        if not m:
            raise ValueError(f"malformed record in {label} at line {number}")
        name = safe_name(m[2])
        if name.casefold() in seen or name.casefold() == RELEASE.casefold():
            raise ValueError(f"duplicate or self-referential record in {label}: {name}")
        seen.add(name.casefold())
        result[name] = m[1]
    if not result:
        raise ValueError(f"empty manifest {label}")
    return result


def same_paths(expected, actual, label):
    if expected != actual:
        raise ValueError(f"{label} mismatch: missing {sorted(expected - actual)[:8]}, "
                         f"extra {sorted(actual - expected)[:8]}")


def index_paths():
    if not (ROOT / ".git").exists():
        return None
    data = subprocess.check_output(
        ["git", "-C", str(ROOT), "-c", "core.fsmonitor=false", "ls-files", "--cached", "-z"])
    names = [safe_name(s.decode("utf-8")) for s in data.split(b"\0") if s]
    if len(set(names)) != len(names):
        raise ValueError("duplicate or unmerged Git index entries")
    return set(names)


def lean_paths():
    base = ROOT / "GiugaLean"
    unlinked(base)
    def fail(error):
        raise error
    paths = set()
    for current, dirs, names in os.walk(base, onerror=fail):
        folder = Path(current)
        if folder == base:
            dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
        for d in dirs:
            unlinked(folder / d)
        for file in names:
            if file.casefold().endswith(".lean"):
                name = (folder / file).relative_to(ROOT).as_posix()
                if not MODULE.fullmatch(name):
                    raise ValueError(f"unsupported Lean source location: {name}")
                paths.add(name)
    return paths


def verify(allow_eol):
    converted = set()

    def check(name, digest):
        data = read(name)
        if matches(data, digest):
            return data
        if not name.lower().endswith(".pdf") and b"\0" not in data and eol_match(data, digest):
            converted.add(name)
            return data
        raise ValueError(f"{name} (SHA-256 mismatch)")

    # Pin the two manifests before trusting any of their paths.
    archived = {WORKFLOW: WORKFLOW_HASH, **MANIFESTS}
    for path, digest in MANIFESTS.items():
        parent = Path(path).parent
        for name, value in parse(check(path, digest), path).items():
            key = (parent / name).as_posix()
            if key in archived:
                raise ValueError(f"overlapping archive entries: {key}")
            archived[key] = value
    if len(archived) != 144 or sum(s.endswith(".lean") for s in archived) != 79:
        raise ValueError("incorrect archive inventory")

    release = parse(read(RELEASE), RELEASE)
    for name, expected in archived.items():
        if release.get(name) != expected:
            raise ValueError(f"release differs from the archived hash for {name}")
    index = index_paths()
    if index is not None:
        same_paths(set(release) | {RELEASE}, index, "tracked file list")
    expected = {p for p in release if p.casefold().endswith(".lean")}
    same_paths(expected, lean_paths(), "Lean source inventory")
    for name, digest in release.items():
        check(name, digest)

    if converted:
        print(f"Line endings differ in {len(converted)} text file(s).")
        for name in sorted(converted)[:5]:
            print(f"  {name}")
        if len(converted) > 5:
            print(f"  ... plus {len(converted) - 5} more")
        print("Use an unchanged checkout or re-extract the original archive before replay.")
        if not allow_eol:
            raise ValueError("exact bytes required. Use --allow-eol for a text comparison only.")
    method = "except for the reported line endings" if converted else "byte for byte"
    print(f"PASS  All 144 archived files match {method}, including 79 Lean sources.")
    print(f"PASS  {len(release)} release hashes match {method}, including {len(expected)} Lean sources.")
    if index is None:
        print("No Git index in this directory. The inventory comes from the release manifest.")
    else:
        print(f"PASS  All {len(index)} tracked paths are accounted for, including {RELEASE}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-eol", action="store_true",
                        help="allow only LF/CRLF differences in text, reported separately")
    args = parser.parse_args()
    print(f"Reference revision {REVISION}")
    print("File comparison only. No Lean build or numerical replay is performed.")
    try:
        verify(args.allow_eol)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"FAIL  {exc}")


if __name__ == "__main__":
    main()
