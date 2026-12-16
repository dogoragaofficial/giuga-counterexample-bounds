"""Regression tests for the comparison driver.
Run python -B test_compare_proofs.py. Set LEAN_TEST_BIN to a Lean 4.35.0 bin
directory to exercise the verifier with tiny, deliberately synthetic inputs.
These fixtures test the driver only and prove no facts about Giuga's problem.
"""
import contextlib
import io
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROJECT = HERE
sys.path.insert(0, str(PROJECT))
import compare_proofs as driver

LOG = (PROJECT / "verification.txt").read_text(encoding="utf-8")
REF = driver.baseline(LOG)
OLD, NEW = driver.FIRST, driver.SECOND
REMOVED = {n for n in REF[1] if ".pool_eq." in n or ".noRoot" in n}
REVISED = tuple(a - REMOVED for a in REF)


def report(name, axioms):
    return "'" + name + "' depends on axioms: [" + ",\n ".join(sorted(axioms, reverse=True)) + "]\n"


def simulated():
    out = "".join(f"[OK] {p}.lean (0.4 s)\n" for p in
                  ["FactorCount", "LargestPrime", "Bounds", "SecondBounds",
                   "CompareProofs", "CompareSecondOnly"])
    out += "GIUGA_SECOND_ISOLATED\n" + report(NEW[2], REVISED[2]) + "GIUGA_SECOND_END\n"
    out += "GIUGA_COMPARISON_BEGIN\n"
    for names, axioms in [(OLD, REF), (NEW, REVISED)]:
        for n, allowed in zip(names, axioms):
            out += report(n, allowed)
    return out + "GIUGA_COMPARISON_END\nChecked 6 source modules in 1.0 seconds.\n"


class Reports(unittest.TestCase):
    def compare(self, log):
        with contextlib.redirect_stdout(io.StringIO()):
            driver.compare(log, REF)

    def test_recorded_comparison(self):
        # Check the shipped excerpts as data, separately from any fresh build.
        recorded = (PROJECT / "comparison.txt").read_text(encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()):
            driver.compare_evidence(recorded, REF)
            driver.check_auxiliary(recorded, REF)
        first = LOG[LOG.index("theorem Giuga.counterexample_bounds :"):].split("\nChecked ")[0].strip()
        self.assertIn(first, recorded)

    def test_baseline(self):
        self.assertEqual(list(map(len, REF)), [3, 27, 27])
        self.assertEqual(driver.baseline(LOG.replace("propext, Classical.choice", "Classical.choice, propext")), REF)
        for bad in ["", LOG[:-50], LOG.replace("high_alloc._native", "other_alloc._native"),
                    LOG.replace("Classical.choice", "sorryAx"), LOG + LOG]:
            with self.assertRaises(ValueError):
                driver.baseline(bad)

    def test_reordered_and_reduced(self):
        self.assertEqual(len(REMOVED), 4)
        self.assertEqual([len(s - driver.STANDARD) for s in REVISED], [0, 20, 20])
        self.compare(simulated())

    def test_exact_native_profile(self):
        retained = REVISED[1] - driver.STANDARD
        one = sorted(retained)[0]
        for i in [1, 2]:
            good = report(NEW[i], REVISED[i])
            for pool in REMOVED:
                for bad in [REF[i], REVISED[i] | {pool}, REVISED[i] - {one},
                            (REVISED[i] - {one}) | {pool}, REVISED[i] - {"Quot.sound"}, REF[0]]:
                    with self.subTest(i=i, pool=pool, length=len(bad)), self.assertRaises(ValueError):
                        self.compare(simulated().replace(good, report(NEW[i], bad)))

    def test_isolated_witness(self):
        good = report(NEW[2], REVISED[2])
        for bad in ["", report(NEW[2], REF[2]), good + good]:
            with self.assertRaises(ValueError):
                self.compare(simulated().replace(good, bad, 1))

    def test_new_axiom_every_position(self):
        for names, sets in [(OLD, REF), (NEW, REVISED)]:
            for i, theorem in enumerate(names):
                with self.subTest(theorem=theorem), self.assertRaises(ValueError):
                    self.compare(simulated().replace(report(theorem, sets[i]), report(theorem, sets[i] | {"unexpected"})))

    def test_same_size_swap_and_count_contamination(self):
        for i, replacement in [(0, REF[1]), (1, (REVISED[1] - {"propext"}) | {"unexpected"})]:
            with self.assertRaises(ValueError):
                self.compare(simulated().replace(report(NEW[i], REVISED[i]), report(NEW[i], replacement)))

    def test_supplementary_report(self):
        self.compare(report("Giuga.Second.classical_bounds", REVISED[1]) + simulated())
        with self.assertRaises(ValueError):
            self.compare(report("Giuga.Second.classical_bounds", REF[1]) + simulated())
        with self.assertRaises(ValueError):
            self.compare(report("Giuga.Second.smallPool", REVISED[1]) + simulated())
        with self.assertRaises(ValueError):
            self.compare(report("Giuga.Second.noncore_prime", REVISED[1]) + simulated())
        with self.assertRaises(ValueError):
            self.compare(report("Giuga.Second.other", {"unexpected"}) + simulated())

    def test_auxiliary_coverage(self):
        first = report("Giuga.Second.classical_bounds", REVISED[2])
        more = "".join(report(n, driver.STANDARD) for n in sorted(driver.KERNEL_ONLY))
        with contextlib.redirect_stdout(io.StringIO()):
            driver.check_auxiliary(first + more, REF)
        for bad in (first, more, first + more + more, first + more.replace("propext", "extra"),
                    report("Giuga.Second.classical_bounds", REF[2]) + more):
            with self.assertRaises(ValueError):
                driver.check_auxiliary(bad, REF)

    def test_incomplete_ambiguous_failed(self):
        s = simulated()
        for word in ["GIUGA_SECOND_ISOLATED", "GIUGA_SECOND_END", "GIUGA_COMPARISON_BEGIN",
                     "GIUGA_COMPARISON_END", "Checked 6", "[OK] CompareSecondOnly.lean", report(NEW[1], REVISED[1])]:
            for replacement in ["", word + "\n" + word]:
                with self.subTest(word=word[:20], replacement=replacement[:20]), self.assertRaises(ValueError):
                    self.compare(s.replace(word, replacement))
        for bad in ["sorryAx", "[FAIL]", "declaration uses `sorry`"]:
            with self.assertRaises(ValueError):
                self.compare(bad + "\n" + s)

    def test_malformed(self):
        for t in ["[a,]", "[a,a]", "[a, b", "[hello world]", "[x] garbage", "[]"]:
            with self.assertRaises(ValueError):
                driver.reports("'T' depends on axioms: " + t, ("T",))
        self.assertEqual(driver.reports("'T' does not depend on any axioms", ("T",)), {"T": set()})


@unittest.skipUnless(os.environ.get("LEAN_TEST_BIN"), "set LEAN_TEST_BIN to test Lean")
class LeanProbe(unittest.TestCase):
    """Use a toy claim about reflexivity, exercising the real graph and type checks."""
    def run_case(self, variant):
        with tempfile.TemporaryDirectory(dir=HERE, prefix="fixture-") as path:
            root = Path(path)
            for name in ["verify.py", "lean-toolchain"]:
                shutil.copyfile(PROJECT / name, root / name)
            def put(module, text):
                (root / (module + ".lean")).write_text(text, encoding="utf-8")
            # Deliberately use one nonstandard test assumption. No part of it is
            # used to check the actual proofs.
            put("Data", """import Init
namespace Giuga
def IsGiugaCounterexample (n : Nat) := n = n
axiom exampleAssumption : ∀ n : Nat, n = n
end Giuga
""")
            put("FactorCount", """import Data
theorem Giuga.power_sum_8146 {n : Nat} (_ : n = n) : n = n := Giuga.exampleAssumption n
""")
            put("LargestPrime", """import Data
theorem Giuga.power_sum_740189 {n : Nat} (_ : n = n) : n = n := Giuga.exampleAssumption n
""")
            put("Bounds", """import FactorCount
import LargestPrime
theorem Giuga.counterexample_bounds {n : Nat} (h : n = n) : n = n ∧ n = n :=
  ⟨Giuga.power_sum_8146 h, Giuga.power_sum_740189 h⟩
""")
            put("Bridge", "import " + ("FactorCount" if variant == "indirect" else "Data") + "\n")
            second = """import Bridge
namespace Giuga.Second
theorem count {n : Nat} (_ : IsGiugaCounterexample n) : n = n := exampleAssumption n
theorem prime {n : Nat} (_ : IsGiugaCounterexample n) : n = n := exampleAssumption n
theorem counterexample_bounds {m : Nat} (hm : m = m) : m = m ∧ m = m := ⟨count hm, prime hm⟩
end Giuga.Second
"""
            if variant == "binder":
                second = second.replace("{m : Nat}", "(m : Nat)")
            if variant == "different":
                second = second.replace("m = m ∧ m = m := ⟨count hm, prime hm⟩", "m = m := count hm")
            if variant == "direct":
                second = "import Bounds\n" + second
            put("SecondBounds", second)
            cmp = (PROJECT / "CompareProofs.lean").read_text(encoding="utf-8")
            a, b = cmp.index("private theorem specification"), cmp.index("-- Expr.eqv")
            cmp = cmp[:a] + """private theorem specification {n : Nat} (h : n = n) : n = n ∧ n = n :=
  Giuga.counterexample_bounds h
example {n : Nat} (h : Giuga.IsGiugaCounterexample n) : n = n := Giuga.Second.count h
example {n : Nat} (h : Giuga.IsGiugaCounterexample n) : n = n := Giuga.Second.prime h
""" + cmp[b:]
            put("CompareProofs", cmp)
            newenv = {"PATH": os.environ["LEAN_TEST_BIN"] + os.pathsep + os.environ["PATH"], "LEAN_PATH": ""}
            out = io.StringIO()
            with patch.object(driver, "ROOT", root), patch.dict(os.environ, newenv), contextlib.redirect_stdout(out):
                try:
                    log = driver.build(1)
                except ValueError:
                    return False, out.getvalue()
                driver.compare(log, ({"Giuga.exampleAssumption"},) * 3)
                with self.assertRaises(ValueError):
                    driver.compare(log, REF)
                return True, log

    def test_actual_lean(self):
        for variant in os.getenv("LEAN_TEST_CASES", "valid indirect direct binder different").split():
            with self.subTest(variant=variant):
                ok, log = self.run_case(variant)
                if variant == "valid":
                    self.assertTrue(ok, log)
                else:
                    self.assertFalse(ok, log)
                    self.assertIn("forbidden transitive import" if variant in ("direct", "indirect") else
                                  "theorem type or binder mismatch", log)


if __name__ == "__main__":
    unittest.main(verbosity=2)
