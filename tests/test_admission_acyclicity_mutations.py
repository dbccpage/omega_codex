"""Statement mutations of AdmissionAcyclicity that must fail to compile.

Each mutation weakens, strengthens, or drops one hypothesis of an admission
acyclicity or retention theorem. A mutation that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean
mutation tests.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/AdmissionAcyclicity.lean"

MUTATIONS = {
    "M1_drop_keep_branch": [
        "    s = r ∨ regime4Measure r < regime4Measure s := by\n  cases it with\n",
        "    regime4Measure r < regime4Measure s := by\n  cases it with\n"
    ],
    "M2_reversal_to_self": [
        "    ¬ ∃ δ : List Item4, applyDelta4 U0_4 δ = some U1_4 := by\n",
        "    ¬ ∃ δ : List Item4, applyDelta4 U0_4 δ = some U0_4 := by\n"
    ],
    "M3_two_cycle_drop_distinct": [
        "    (roundtrip : ∀ x, decode (encode x) = x) (a b : α) (hab : a ≠ b)\n",
        "    (roundtrip : ∀ x, decode (encode x) = x) (a b : α)\n"
    ],
    "M4_repeat_not_identity": [
        "    applyItem4 U0_4 (.newInst 0 [0]) = some U0_4 ∧\n",
        "    applyItem4 U0_4 (.newInst 0 [0]) ≠ some U0_4 ∧\n"
    ],
    "M5_no_return_any_step": [
        "theorem properStep4_no_return (r : Regime4) : ¬ PlusStep ProperStep4 r r :=\n",
        "theorem properStep4_no_return (r : Regime4) :\n    ¬ PlusStep (fun a b => ∃ it : Item4, applyItem4 a it = some b) r r :=\n"
    ],
    "M6_retention_reversed": [
        "    (h : applyDelta4 r δ = some s) (hi : i ∈ r.insts) : i ∈ s.insts := by\n  induction δ generalizing r with\n",
        "    (h : applyDelta4 r δ = some s) (hi : i ∈ s.insts) : i ∈ r.insts := by\n  induction δ generalizing r with\n"
    ],
    "M7_cycle_drop_backward": [
        "    (hf : applyDelta4 r forward = some s) (hb : applyDelta4 s backward = some r) :\n    s = r := by\n",
        "    (hf : applyDelta4 r forward = some s) :\n    s = r := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AdmissionAcyclicityMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "AdmissionAcyclicity"], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "AdmissionAcyclicityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
