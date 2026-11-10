"""Statement mutations of CarryingMapObstruction that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a stated
fact becomes false. Gated like the other real-Lean mutation tests. The module imports
IdentificationObstruction, so mutants compile with plain `lean` against the built library
(`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/CarryingMapObstruction.lean"

MUTATIONS = {
    "M1_split_mono_direction_swapped": [
        "{k : Nat} (ht : Split t k) : Split s k :=\n  let",
        "{k : Nat} (ht : Split s k) : Split t k :=\n  let"
    ],
    "M2_least_split_bound_reversed": [
        "(ht : LeastSplit t k') : k ≤ k' :=",
        "(ht : LeastSplit t k') : k' ≤ k :="
    ],
    "M3_removes_drops_terms_clause": [
        "  (∀ z, z ∈ t.T ↔ z ∈ s.T) ∧ (∀ q,",
        "  True ∧ (∀ q,"
    ],
    "M4_loop_never_cleared_negation_dropped": [
        "    ¬ t.Legal := by\n  obtain ⟨q, hq⟩ := h.carries\n  obtain ⟨x, hx⟩ := hl",
        "    t.Legal := by\n  obtain ⟨q, hq⟩ := h.carries\n  obtain ⟨x, hx⟩ := hl"
    ],
    "M5_carries_name_a_to_b": [
        "  name_a : q s.a = t.a\n",
        "  name_a : q s.a = t.b\n"
    ],
    "M6_obstructed_images_merge_same_term": [
        "∃ w, Image (merge (q u) (q v)) t.Rel w w",
        "∃ w, Image (merge (q u) (q u)) t.Rel w w"
    ],
    "M7_triangle_two_split_claimed": [
        "Split path 2 ∧ ¬ Split tri 2 ∧ Split tri 3 :=",
        "Split path 2 ∧ Split tri 2 ∧ Split tri 3 :="
    ],
    "M8_no_pair_fixture_has_pair": [
        "def stateN : St := ⟨[0, 1], [], 0, 1⟩",
        "def stateN : St := ⟨[0, 1], [(0, 1)], 0, 1⟩"
    ],
    "M9_split_same_colour_inside": [
        "∀ p ∈ s.A, c p.1 ≠ c p.2",
        "∀ p ∈ s.A, c p.1 = c p.2"
    ],
    "M10_legality_flips_along_reach": [
        "(h : Reach s t) : s.Legal ↔ t.Legal :=",
        "(h : Reach s t) : s.Legal ↔ ¬ t.Legal :="
    ],
    "M11_step_equals_removal": [
        "(p : Nat × Nat) : ¬ Removes s t p := by",
        "(p : Nat × Nat) : Removes s t p := by"
    ],
    "M12_unreachable_without_asserted_pair": [
        "(hab : (s.a, s.b) ∈ s.A)\n    (h : Reach s t) : ¬ ∃ r,",
        "(h : Reach s t) : ¬ ∃ r,"
    ],
    "M13_identify_allowed_with_pair_asserted": [
        "(h1 : (u, v) ∉ s.A) (h2 : (v, u) ∉ s.A) : Step3 s (s.identify u v)",
        "(h1 : (u, v) ∈ s.A) (h2 : (v, u) ∉ s.A) : Step3 s (s.identify u v)"
    ],
    "M15_obstruction_persists_pair_swapped": [
        "∃ q, Carries q s t ∧ (q u, q v) ∈ t.A := by",
        "∃ q, Carries q s t ∧ (q v, q u) ∈ t.A := by"
    ],
    "M16_zero_split_not_excluded": [
        "theorem split_zero_false (s : St) : ¬ Split s 0 :=",
        "theorem split_zero_false (s : St) : ¬ Split s 1 :="
    ],
    "M17_least_split_path_three": [
        "theorem least_split_path : LeastSplit path 2 := by",
        "theorem least_split_path : LeastSplit path 3 := by"
    ],
    "M14_removal_fixture_wrong_pair": [
        "    Removes tri path (0, 2) ∧ Split path 2",
        "    Removes tri path (0, 1) ∧ Split path 2"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CarryingMapObstructionMutationTests(unittest.TestCase):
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
            path = tmp / "CarryingMapObstructionMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
