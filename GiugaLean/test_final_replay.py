"""Fast regression tests for final_replay.py. No Lean processes are launched.

The fixtures combine archived reports with explicitly synthetic records.
They test the transcript parser and source inventory, not any theorem.
Run from GiugaLean with python3 -B test_final_replay.py.
"""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import final_replay as replay

ROOT = Path(__file__).resolve().parent
OLD_LOG = (ROOT / "comparison.txt").read_text(encoding="utf-8")
BASE = (ROOT / "verification.txt").read_bytes()
SUPPLEMENT = (ROOT / "supplement-audit.txt").read_text(encoding="utf-8")
VERSION = BASE.decode("utf-8").splitlines()[0]
FINAL = "GIUGA_FINAL_BEGIN\n'Fixture.only' depends on axioms: [propext]\nGIUGA_FINAL_END"
FILES = {name: b"test input" for name in (
    *replay.BLOCKS, "FactorCount.lean", "LargestPrime.lean", "Bounds.lean",
    "SecondBounds.lean", "Giuga/Defs.lean", "Unused.lean"
)}
FILES["verification.txt"] = BASE


def recorded(module):
    a, b = replay.BLOCKS[module]
    return OLD_LOG[OLD_LOG.index(a):OLD_LOG.index(b)+len(b)]


def fixture(files=FILES):
    # The extra reports of Second.count and Second.prime in SupplementAudit
    # are intentional. The two proof comparisons must agree on their sets.
    bodies = {
        replay.PROBE: recorded(replay.PROBE),
        "CompareProofs.lean": recorded("CompareProofs.lean"),
        "SupplementAudit.lean": SUPPLEMENT,
        "FinalAudit.lean": FINAL,
        "SecondBounds.lean": "\n".join(
            match[0] for match in replay.archived.REPORT.finditer(OLD_LOG)
            if match[1] in replay.archived.KERNEL_ONLY | {"Giuga.Second.classical_bounds"}),
    }
    modules = [name for name in files if name.endswith(".lean")]
    log = replay.HEADER + replay.fingerprint(files) + "\n" + VERSION + "\n"
    for name in modules:
        log += f"[OK] {name} (0.1 s)\n{bodies.get(name, '')}\n"
    return log + f"Checked {len(modules)} source modules in 1.0 seconds.\n"


def simulated_check(raw):
    if FINAL not in raw:
        raise ValueError("the final fixture report changed")


class Transcript(unittest.TestCase):
    def setUp(self):
        mock = patch.dict(sys.modules, {"final_checks": SimpleNamespace(check=simulated_check)})
        mock.start()
        self.addCleanup(mock.stop)
        self.log = fixture()

    def reject(self, *logs):
        for log in logs:
            with self.subTest(case=logs.index(log)), self.assertRaises(ValueError):
                replay.audit(log, FILES)

    def test_joint_log_and_tee(self):
        summary = replay.audit(self.log, FILES)
        self.assertIn("Same elaborated statements", summary)
        self.assertIn("All 10 auxiliary reports", summary)
        self.assertIn("Matched 40 assumption reports", summary)
        self.assertIn("20 archived, 0 revised", summary)
        self.assertIn("9 project modules", summary)
        self.assertEqual(replay.audit(self.log + summary, FILES), summary)
        self.assertEqual(replay.audit(self.log.replace("Giuga/Defs", "Giuga\\Defs"), FILES), summary)

    def test_wrong_version_or_source(self):
        self.reject(self.log.replace("4.35.0", "4.34.0"), self.log.replace("eb6cafb", "abcdeff"))
        with self.assertRaisesRegex(ValueError, "fingerprint"):
            replay.audit(self.log, dict(FILES, **{"Unused.lean": b"changed"}))

    def test_kernel_systems_and_headline_dependencies(self):
        for branch in ("Small", "High"):
            name = f"Giuga.Systems.Kernel.checked{branch}"
            dependency = f"Giuga.Systems.checked{branch}._native.native_decide.ax_1_1"
            self.reject(self.log.replace(f"'{name}'", "'Giuga.Missing'"))
            for theorem in (name, *replay.audit_supplement.NEW):
                with self.subTest(branch=branch, theorem=theorem):
                    report = next(m for m in replay.archived.REPORT.finditer(SUPPLEMENT)
                                  if m[1] == theorem)
                    extra = ", " + report[2] if report[2] else ""
                    dirty = f"'{theorem}' depends on axioms: [{dependency}{extra}]"
                    self.reject(self.log.replace(report[0], dirty))

    def test_omission_including_unused_module(self):
        # Even a plausible completion count cannot mask an omitted source.
        self.reject(self.log.replace("[OK] Unused.lean (0.1 s)\n", "").replace("Checked 10", "Checked 9"),
                    self.log.replace("Unused.lean", "Giuga\\Defs.lean"),
                    self.log.replace("Unused.lean", "NotBuilt.lean"),
                    self.log.replace("Unused.lean", "Giuga/../Unused.lean"),
                    self.log.replace("Unused.lean", "/absolute/Unused.lean"),
                    self.log.replace("Unused.lean", "C:\\Temp\\Unused.lean"),
                    self.log.replace("Unused.lean", "Unused,Bounds.lean"))

    def test_wrong_marker_owner_or_order(self):
        for module, (start, end) in replay.BLOCKS.items():
            body = self.log[self.log.index(start):self.log.index(end)+len(end)]
            self.reject(self.log.replace(start, start + "\n" + start),
                        self.log.replace(end, ""),
                        self.log.replace(body, end + "\n" + start),
                        self.log.replace(body, "").replace("Checked 10", body + "\nChecked 10"))

    def test_reject_incomplete_or_dirty(self):
        self.reject(self.log + self.log, self.log[:-12], self.log.replace("Checked 10", "Checked 11"),
                    self.log.replace("Fixture.only", "sorryAx"),
                    self.log.replace("[OK] Unused", "[FAIL] Unused"),
                    self.log + "[OK] Another.lean (0.1 s)\n",
                    self.log + "[FAIL] additional errors\n",
                    self.log.replace("Unused.lean (0.1 s)", "Unused.lean (bad)"))

    def test_all_four_audit_layers(self):
        self.reject(self.log.replace("Giuga.Second.prime'", "Giuga.Second.bogus'", 1),
                    self.log.replace("Giuga.Second.noncore_prime'", "Giuga.Second.fake'"),
                    self.log.replace("Giuga.Strengthened.smallVertices'", "Giuga.Strengthened.changed.", 1),
                    self.log.replace("Fixture.only", "Fixture.other"),
                    self.log.replace(SUPPLEMENT, SUPPLEMENT.replace("Classical.choice", "extra", 1)))

    def test_report_does_not_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "report.log"
            path.write_text(self.log, encoding="utf-8")
            output = io.StringIO()
            with (patch.object(replay, "snapshot", return_value=FILES),
                  patch.object(replay, "build", side_effect=AssertionError),
                  patch.object(sys, "argv", ["final_replay.py", "--report", str(path)]),
                  redirect_stdout(output)):
                replay.main()
            self.assertIn("No Lean process was run", output.getvalue())

    def test_detect_live_changes(self):
        with (patch.object(replay, "snapshot", side_effect=[FILES, {}]),
              patch.object(replay, "build", return_value=self.log),
              patch.object(sys, "argv", ["final_replay.py"]),
              self.assertRaisesRegex(ValueError, "changed during verification")):
            replay.main()


class Sources(unittest.TestCase):
    def test_workspace_layout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Giuga").mkdir()
            (root / ".lake").mkdir()
            (root / ".lake" / "External.lean").touch()
            (root / "Giuga" / "Defs.lean").touch()
            (root / "Main.lean").touch()
            self.assertEqual(set(replay.discover(root)), {replay.PROBE, "Main.lean", "Giuga/Defs.lean"})

    def test_unsupported_layout(self):
        for name in (replay.PROBE, replay.PROBE.lower(), "Giuga.Defs.lean",
                     "Bad,Name.lean", "Other/Skipped.lean", "Giuga/nested/Test.lean"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
                with self.assertRaisesRegex(ValueError, "Lean path"):
                    replay.discover(root)

    def test_dependency_shadowing(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            for name in ("clean", "old/Giuga", "probe"):
                (p / name).mkdir(parents=True)
            (p / "old/Giuga/Defs.olean").touch()
            (p / "probe/CompareSecondOnly.olean").touch()
            paths = os.pathsep.join(str(p / n) for n in ("clean", "old", "probe", "nonexistent"))
            self.assertEqual(replay.dependencies(paths, {"Giuga/Defs.lean", replay.PROBE}),
                             str((p / "clean").resolve()))

    def test_one_invocation_enumerates_every_target(self):
        # A tiny Python stub only inspects the argument vector and inputs.
        stub = b"""from pathlib import Path
import sys
targets=sys.argv[sys.argv.index('--target')+1].split(',')
actual=sorted('.'.join(p.with_suffix('').parts) for p in Path('.').rglob('*.lean'))
if targets!=actual or len(set(targets))!=len(targets): raise ValueError('incomplete target list')
print('ALL_TARGETS',len(targets))
"""
        files = {**FILES, "verify.py": stub, "lean-toolchain": b"fixture"}
        with redirect_stdout(io.StringIO()):
            output = replay.build(files, 1)
        self.assertEqual(output.count("ALL_TARGETS 10"), 1)


if __name__ == "__main__":
    unittest.main()
