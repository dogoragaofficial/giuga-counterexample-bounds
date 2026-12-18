"""Negative tests against the delivered final theorem report."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import unittest

import final_checks as audit

REPORT = Path(__file__).with_name("final-audit.txt").read_text(encoding="utf-8-sig")


class ReportTests(unittest.TestCase):
    def accept(self, text):
        output = io.StringIO()
        with redirect_stdout(output):
            audit.check(text)
        self.assertIn("Matched 19 final assumption reports.", output.getvalue())

    def reject(self, text):
        self.assertNotEqual(text, REPORT)
        with self.assertRaises(ValueError):
            self.accept(text)

    def test_complete(self):
        self.accept(REPORT)

    def test_each_theorem_required(self):
        for name in audit.PURE | audit.SCAN | {audit.ALL}:
            with self.subTest(theorem=name):
                self.reject(REPORT.replace(f"'{name}'", "'Giuga.Altered'"))

    def test_native_names_exact(self):
        for name in audit.NATIVE_SCAN:
            with self.subTest(dependency=name):
                self.reject(REPORT.replace(name, "Giuga.Altered._native.native_decide.ax_1_1"))

    def test_conjunction_rejects_either_old_system_check(self):
        prefix = f"'{audit.ALL}' depends on axioms: ["
        for branch in ("Small", "High"):
            dependency = f"Giuga.Systems.checked{branch}._native.native_decide.ax_1_1"
            with self.subTest(dependency=dependency):
                self.reject(REPORT.replace(prefix, prefix + dependency + ", "))
                # Even a swap preserving the number of compiled checks must fail.
                before, after = REPORT.split(prefix)
                self.reject(before + prefix + after.replace(next(iter(audit.NATIVE_SCAN)), dependency))

    def test_no_extra_trust(self):
        start = REPORT.index(audit.BEGIN)
        text = REPORT[:start] + REPORT[start:].replace("[propext", "[Giuga.Unproved, propext", 1)
        self.reject(text)
        self.reject(REPORT + "\nsorryAx")
        self.reject(REPORT + "\n[FAIL]")

    def test_delimiters(self):
        self.reject(REPORT + REPORT)
        self.reject(REPORT.replace(audit.BEGIN, ""))
        self.reject(REPORT.replace(audit.END, ""))
        self.reject(REPORT.replace(audit.END, "unexpected text\n" + audit.END))


if __name__ == "__main__":
    unittest.main()
