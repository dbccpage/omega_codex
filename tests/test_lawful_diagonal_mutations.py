"""Statement mutations of LawfulDiagonal that must fail to compile.

Each mutation changes one definition, one theorem statement or one fixture so that a stated fact
becomes false. Gated like the other real-Lean mutation tests. The module imports
InternalMetatheory, so the mutants compile with plain `lean` against the built library
(`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/LawfulDiagonal.lean"

MUTATIONS = {
    "M1_opdiag_appends_nothing": [
        "  | some c => { ev c w e with data := (ev c w e).data ++ [0] }\n",
        "  | some c => { ev c w e with data := (ev c w e).data ++ [] }\n"
    ],
    "M2_lawful_against_wrong_target": [
        "  ∀ w e, supp (f w e) = supp (step w e)\n",
        "  ∀ w e, supp (f w e) = supp w\n"
    ],
    "M3_diag_agrees_at_wrong_event": [
        "    supp (diagEvent cs ev genesis (.note 0)) = supp (step genesis (.note 0)) := rfl\n",
        "    supp (diagEvent cs ev genesis (.note 0)) = supp (step genesis (.admitTok 0)) := rfl\n"
    ],
    "M4_escape_iff_right_side_equal": [
        "      (∀ c ∈ cs, ∃ w e, supp (ev c w e) ≠ supp (step w e)) := by\n",
        "      (∀ c ∈ cs, ∃ w e, supp (ev c w e) = supp (step w e)) := by\n"
    ],
    "M5_no_escape_drops_lawful_code": [
        "    {c0 : C} (hc : c0 ∈ cs) (hcode : Lawful (ev c0)) (f : World -> Event -> World)\n",
        "    {c0 : C} (hc : c0 ∈ cs) (f : World -> Event -> World)\n"
    ],
    "M6_opdiag_claimed_step_unlawful": [
        "    ¬ Lawful (opDiag cs ev) := by\n",
        "    ¬ Lawful step := by\n"
    ],
    "M7_index_world_length_off_by_one": [
        "(indexWorld i).data.length = i :=\n",
        "(indexWorld i).data.length = i + 1 :=\n"
    ],
    "M8_fixture_wrong_event_for_escape": [
        "    exact ⟨genesis, .admitTok 0, by decide⟩\n",
        "    exact ⟨genesis, .note 0, by decide⟩\n"
    ],
    "M9_fixture_opdiag_claimed_lawful": [
        "    ¬ Lawful (opDiag [()] (fun _ => step)) :=\n",
        "    Lawful (opDiag [()] (fun _ => step)) :=\n"
    ],
    "M10_operational_tower_every_function": [
        "    ∃ f : World -> Event -> World, ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e) :=\n",
        "    ∀ f : World -> Event -> World, ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e) :=\n"
    ],
    "M11_length_helper_plus_two": [
        "(ev c w e).data.length + 1 := by\n",
        "(ev c w e).data.length + 2 := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LawfulDiagonalMutationTests(unittest.TestCase):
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
            path = tmp / "LawfulDiagonalMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
