"""Rebuild every Giuga module and audit the joint and isolated declarations.

From GiugaLean, after fetching the pinned mathlib cache, run
    lake env python3 -B final_replay.py --jobs 1 --save replay.log
To check the contents of a saved log against this source tree without Lean, run
    python3 -B final_replay.py --report replay.log
A saved transcript is evidence from a particular run. Its checksum binds the
input bytes but cannot authenticate the log or replace a new build.
"""
from __future__ import annotations

import argparse
from contextlib import redirect_stdout
import hashlib
import io
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import audit_supplement
import compare_proofs as archived

ROOT = Path(__file__).resolve().parent
PROBE = "CompareSecondOnly.lean"
# SHA-256 of GiugaLean/SHA256SUMS at the archived verification commit 4701e7c.
MANIFEST = "fe81d37b7f4d702eccedd9859e5d50253a2bf8d9f108483c8a57469a3dce9301"
HEADER = "GIUGA_REPLAY_SHA256 "
VERSION = re.compile(r"Lean \(version 4\.35\.0, [\w.-]+, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release\)")
MODULE = re.compile(r"(?:Giuga/)?[a-zA-Z][a-zA-Z0-9_]*\.lean")
BUILD = re.compile(r"^\[OK\] (\S+\.lean) \(\d+\.\d+ s\)$", re.M)
COMPLETE = re.compile(r"^Checked \d+ source modules in \d+\.\d+ seconds\.$", re.M)
BLOCKS = {
    PROBE: ("GIUGA_SECOND_ISOLATED", "GIUGA_SECOND_END"),
    "CompareProofs.lean": ("GIUGA_COMPARISON_BEGIN", "GIUGA_COMPARISON_END"),
    "SupplementAudit.lean": (audit_supplement.BEGIN, audit_supplement.END),
    "FinalAudit.lean": ("GIUGA_FINAL_BEGIN", "GIUGA_FINAL_END"),
}


def regular_path(p: Path) -> None:
    st = p.lstat()
    if stat.S_ISLNK(st.st_mode) or getattr(st, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
        raise ValueError(f"linked project path: {p.name}")


def discover(root: Path) -> dict[str, bytes]:
    """Accept exactly the module layouts supported by the archived verify.py."""
    modules = {}
    seen = {PROBE.casefold()}
    def fail(error):
        raise error
    for directory, dirs, names in os.walk(root, onerror=fail):
        parent = Path(directory)
        if parent == root:
            dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
        for d in dirs:
            regular_path(parent / d)
        for name in names:
            if not name.casefold().endswith(".lean"):
                continue
            path = parent / name
            regular_path(path)
            rel = path.relative_to(root).as_posix()
            if not MODULE.fullmatch(rel) or rel.casefold() in seen or not path.is_file():
                raise ValueError(f"unsupported, reserved or ambiguous Lean path: {rel}")
            seen.add(rel.casefold())
            modules[rel] = path.read_bytes()
    modules[PROBE] = archived.PROBE.encode("utf-8")
    return modules


def fingerprint(files: dict[str, bytes]) -> str:
    h = hashlib.sha256()
    for name, data in sorted(files.items()):
        h.update(name.encode("ascii") + b"\0" + hashlib.sha256(data).digest())
    return h.hexdigest()


def snapshot(root: Path) -> dict[str, bytes]:
    files = discover(root)
    for name in ("SHA256SUMS", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "verify.py", "verification.txt", "compare_proofs.py",
                 "audit_supplement.py", "final_checks.py", "final_replay.py"):
        regular_path(root / name)
        files[name] = (root / name).read_bytes()
    manifest = files["SHA256SUMS"]
    if hashlib.sha256(manifest).hexdigest() != MANIFEST:
        raise ValueError("the archived SHA256SUMS changed")
    for line in manifest.decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name.endswith(".lean") or name in files:
            if name not in files or hashlib.sha256(files[name]).hexdigest() != digest:
                raise ValueError(f"missing or changed archived input: {name}")
    missing = BLOCKS.keys() - files.keys()
    if missing:
        raise ValueError(f"missing audit modules: {sorted(missing)}")
    return files


def dependencies(lean_path: str, modules: set[str]) -> str:
    # The driver prepends a fresh object directory. Keep only dependency
    # roots with no pre-existing project objects, including the probe.
    objects = [Path(p).with_suffix(".olean") for p in modules]
    roots = [Path(s).resolve() for s in lean_path.split(os.pathsep) if s]
    return os.pathsep.join(str(p) for p in roots if p.is_dir()
                           and not any((p / obj).exists() for obj in objects))


def build(files: dict[str, bytes], jobs: int) -> str:
    modules = {name for name in files if name.endswith(".lean")}
    targets = sorted(name[:-5].replace("/", ".") for name in modules)
    if len(set(targets)) != len(modules):
        raise ValueError("duplicate module targets")
    # Use one copy and one invocation, so common dependencies build once.
    env = dict(os.environ, PYTHONUTF8="1", PYTHONUNBUFFERED="1")
    env["LEAN_PATH"] = dependencies(env.get("LEAN_PATH", ""), modules)
    cmd = [sys.executable, "-B", "verify.py", "--target", ",".join(targets), "--jobs", str(jobs)]
    with tempfile.TemporaryDirectory(prefix="giuga-replay-") as directory:
        work = Path(directory)
        (work / "Giuga").mkdir()
        for name in modules | {"verify.py", "lean-toolchain"}:
            (work / name).write_bytes(files[name])
        lines = [HEADER + fingerprint(files) + "\n"]
        print(lines[0], end="", flush=True)
        with subprocess.Popen(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8") as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                lines.append(line)
            if proc.wait():
                raise ValueError("verify.py failed")
    return "".join(lines)


def records(raw: str, files: dict[str, bytes]) -> None:
    """Check module membership, order of evidence and ownership of its markers."""
    lines = raw.splitlines()
    if (len(lines) < 3 or lines[0] != HEADER + fingerprint(files)
            or raw.count(HEADER) != 1 or not VERSION.fullmatch(lines[1])):
        raise ValueError("source fingerprint or Lean version mismatch")
    expected = {name for name in files if name.endswith(".lean")}
    runs = list(BUILD.finditer(raw))
    seen = set()
    for index, match in enumerate(runs):
        name = match[1].replace("\\", "/")
        if name not in expected or name in seen:
            raise ValueError(f"unexpected or duplicate build record: {name}")
        seen.add(name)
        if name in BLOCKS:
            start, end = BLOCKS[name]
            stop = runs[index+1].start() if index+1 < len(runs) else len(raw)
            body = raw[match.end():stop]
            if (raw.count(start) != 1 or raw.count(end) != 1 or start not in body.splitlines()
                    or end not in body.splitlines() or body.index(start) >= body.index(end)):
                raise ValueError(f"misplaced, missing or repeated evidence in {name}")
    if expected != seen:
        raise ValueError(f"missing build records: {sorted(expected - seen)}")


def audit(log: str, files: dict[str, bytes]) -> str:
    """Accept the raw saved transcript or that transcript with the exact summary."""
    import final_checks
    ends = list(COMPLETE.finditer(log))
    if len(ends) != 1:
        raise ValueError("missing or repeated build completion")
    raw = log[:ends[0].end()] + "\n"
    trailing = log[ends[0].end():].strip()
    records(raw, files)
    ref = archived.baseline(files["verification.txt"].decode("utf-8"))
    messages = io.StringIO()
    with redirect_stdout(messages):
        archived.compare(raw, ref)
        archived.check_auxiliary(raw, ref)
        print("Supplement audit of the intermediate statements")
        audit_supplement.check(raw)
        print("Final results")
        final_checks.check(raw)
        count = sum(name.endswith(".lean") for name in files)
        print(f"[OK] All {count - 1} project modules and the isolation probe accounted for.")
    summary = messages.getvalue()
    if trailing and trailing != summary.strip():
        raise ValueError("unexpected material after the build completion")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=1, choices=(1, 2))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--report", type=Path, help="check a saved transcript only")
    group.add_argument("--save", type=Path, help="write a new transcript after a successful audit")
    args = parser.parse_args()
    if args.save and (args.save.exists() or args.save.suffix.casefold() in {".lean", ".olean"}):
        raise ValueError("--save needs a new, non-source path")
    files = snapshot(ROOT)
    if args.report:
        print("Inspecting saved evidence only. No Lean process was run.")
        log = args.report.read_text(encoding="utf-8-sig")
    else:
        log = build(files, args.jobs)
    summary = audit(log, files)
    if snapshot(ROOT) != files:
        raise ValueError("project inputs changed during verification")
    if args.save:
        with args.save.open("x", encoding="utf-8", newline="\n") as out:
            out.write(log)
    print(summary, end="")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, ImportError) as exc:
        sys.exit(f"[FAIL] {exc}")
