"""Statement mutations of Computation.TagColouring that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false or its proof no longer applies. A mutation that still
compiles means the theorem did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports WitnessedDifference.SignedGraphBalance,
resolved through LEAN_PATH, so the library build must exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/TagColouring.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_tag_palette_one_too_many": [
        "    Tagged n b es ↔ Colourable n (2 ^ b) es :=",
        "    Tagged n b es ↔ Colourable n (2 ^ b + 1) es :="
    ],
    "M2_apex_palette_off_by_one": [
        "    Colourable n k es ↔ Colourable (n + 1) (k + 1) (apex n es) :=",
        "    Colourable n k es ↔ Colourable (n + 1) (k + 2) (apex n es) :="
    ],
    "M3_apex_attached_to_wrong_vertex": [
        "  es ++ (List.range n).map (fun v => (n, v))",
        "  es ++ (List.range n).map (fun v => (n + 1, v))"
    ],
    "M4_apex_reverse_palette_shrunk": [
        "    Colourable (n + 1) (k + 1) (apex n es) → Colourable n k es := by",
        "    Colourable (n + 1) (k + 1) (apex n es) → Colourable n (k - 1) es := by"
    ],
    "M5_even_closed_for_two_bits": [
        "    Tagged n 1 es ↔ EvenClosed (negSign es) := by",
        "    Tagged n 2 es ↔ EvenClosed (negSign es) := by"
    ],
    "M6_negSign_all_positive": [
        "  es.map (fun e => { u := e.1, v := e.2, c := true })",
        "  es.map (fun e => { u := e.1, v := e.2, c := false })"
    ],
    "M7_frustration_identity_shifted": [
        "    frustration n (negSign es) = es.length - maxCut n es := by",
        "    frustration n (negSign es) = es.length - maxCut n es + 1 := by"
    ],
    "M8_gauge_iff_one_negative": [
        "    Gauge sg s ↔ negCount sg s = 0 := by",
        "    Gauge sg s ↔ negCount sg s = 1 := by"
    ],
    "M9_triangle_one_bit_claimed_for_two_bits": [
        "theorem tri_no_one_bit : ¬ Tagged 3 1 tri := by",
        "theorem tri_no_one_bit : ¬ Tagged 3 2 tri := by"
    ],
    "M10_triangle_frustration_zero": [
        "theorem tri_frustration : frustration 3 (negSign tri) = 1 := by decide",
        "theorem tri_frustration : frustration 3 (negSign tri) = 0 := by decide"
    ],
    "M11_k4_maxcut_five": [
        "theorem k4_maxCut : maxCut 4 k4 = 4 := by decide",
        "theorem k4_maxCut : maxCut 4 k4 = 5 := by decide"
    ],
    "M12_k4_frustration_one": [
        "theorem k4_frustration : frustration 4 (negSign k4) = 2 := by decide",
        "theorem k4_frustration : frustration 4 (negSign k4) = 1 := by decide"
    ],
    "M13_c4_replaced_by_triangle": [
        "theorem c4_one_bit : Tagged 4 1 c4 :=",
        "theorem c4_one_bit : Tagged 4 1 tri :="
    ],
    "M14_twoColB_tests_equal_ends": [
        "  es.all (fun e => sw a e.1 != sw a e.2)",
        "  es.all (fun e => sw a e.1 == sw a e.2)"
    ],
    "M15_gauge_link_one_positive_edge": [
        "theorem tri_negSign : negSign tri = triOdd := rfl",
        "theorem tri_negSign : negSign tri = triRunning := rfl"
    ],
    "M16_maxCut_ge_all_strict": [
        "    ∀ s : Nat → Bool, cutSize es s ≤ maxCut n es := by",
        "    ∀ s : Nat → Bool, cutSize es s < maxCut n es := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TagColouringMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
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
            path = tmp / "TagColouringMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
