"""Statement mutations of LocalToGlobalConfluence that must fail to compile.

Each mutation weakens, strengthens, or drops one hypothesis of a confluence
theorem or flips a fixture verdict. A mutation that still compiles means the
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
SOURCE = ROOT / "lean4/WitnessedDifference/LocalToGlobalConfluence.lean"

MUTATIONS = {
    "M1_newman_without_termination": [
        "    (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step) :\n    IsConfluent Step := by\n",
        "    (h_lc : IsLocallyConfluent Step) :\n    IsConfluent Step := by\n"
    ],
    "M2_fixture_confluent": [
        "theorem kleene_not_confluent : ¬ IsConfluent kleeneStep := by\n",
        "theorem kleene_not_confluent : IsConfluent kleeneStep := by\n"
    ],
    "M3_fixture_terminating": [
        "theorem kleene_not_terminating : ¬ IsTerminating kleeneStep := by\n",
        "theorem kleene_not_terminating : IsTerminating kleeneStep := by\n"
    ],
    "M4_eqv_joinable_without_confluence": [
        "    (h_conf : IsConfluent Step) (x y : C) : Eqv Step x y ↔ Joinable Step x y :=\n",
        "    (x y : C) : Eqv Step x y ↔ Joinable Step x y :=\n"
    ],
    "M5_normal_form_unique_drop_nf": [
        "    (hnf₁ : IsNormalForm Step n₁) (hnf₂ : IsNormalForm Step n₂) : n₁ = n₂ := by\n",
        "    (hnf₁ : IsNormalForm Step n₁) : n₁ = n₂ := by\n"
    ],
    "M6_minimizer_elimination_drop_confluence": [
        "    (h_conf : IsConfluent Step) {x y n_x n_y : C}\n",
        "    {x y n_x n_y : C}\n"
    ],
    "M7_subsumption_drop_normal_form": [
        "    (hx : ReflTransStep Step x n) (hnf : IsNormalForm Step n) : M.select x = n :=\n",
        "    (hx : ReflTransStep Step x n) : M.select x = n :=\n"
    ],
    "M8_terminal_any_reach": [
        "    (hnf : IsNormalForm Step x) (hr : ReflTransStep Step x z) : x = z := by\n",
        "    (hr : ReflTransStep Step x z) : x = z := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LocalToGlobalConfluenceMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "WitnessedDifference.LocalToGlobalConfluence"], cwd=ROOT,
                       check=True, stdout=subprocess.DEVNULL)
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
            path = tmp / "LocalToGlobalConfluenceMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
