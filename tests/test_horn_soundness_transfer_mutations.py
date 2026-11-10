"""Statement mutations of HornSoundnessTransfer that must fail to compile.

Each mutation changes a definition, a theorem statement or a fixture so that it
becomes false. A mutation that still compiles means the theorem did not carry the
content it claims. Gated like the other real-Lean mutation tests. The module imports
PrimitiveDifference, so LEAN_PATH points at the built library.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/HornSoundnessTransfer.lean"

MUTATIONS = {
    "M1_transfers_iff_no_falsum": [
        "    Transfers phi ↔ HasFalsumClause phi := by\n",
        "    Transfers phi ↔ ¬ HasFalsumClause phi := by\n"
    ],
    "M2_transfer_fixture_empty_set_transfers": [
        "    ¬ Transfers [] ∧\n",
        "    Transfers [] ∧\n"
    ],
    "M3_countermodel_transfers_all_types": [
        "    ¬ Transfers [forcesSingleton] :=\n",
        "    Transfers [forcesSingleton] :=\n"
    ],
    "M4_forces_singleton_head_is_xy": [
        "def forcesSingleton : Clause := ⟨[.xx], .atom .ident⟩",
        "def forcesSingleton : Clause := ⟨[.xx], .atom .xy⟩"
    ],
    "M5_pure_fixture_atom_set_transfers": [
        "¬ TransfersAbovePoint [⟨[.xy], .atom .yx⟩] ∧\n",
        "TransfersAbovePoint [⟨[.xy], .atom .yx⟩] ∧\n"
    ],
    "M6_irrefl_clause_head_is_atom": [
        "def irreflClause : Clause := ⟨[.xx], .falsum⟩",
        "def irreflClause : Clause := ⟨[.xx], .atom .xx⟩"
    ],
    "M7_above_point_needs_no_two_points": [
        "    (∃ u v : α, u ≠ v) → Holds r phi → r a b → a ≠ b\n",
        "    Holds r phi → r a b → a ≠ b\n"
    ],
    "M8_mixed_set_fixture_not_transfer": [
        "    Transfers [⟨[], .atom .xy⟩, irreflClause] ∧\n",
        "    ¬ Transfers [⟨[], .atom .xy⟩, irreflClause] ∧\n"
    ],
    "M9_eval_ident_atom_flipped": [
        "  | .ident => x = y\n",
        "  | .ident => x ≠ y\n"
    ],
    "M10_pure_hypothesis_dropped_in_above_point": [
        "theorem pure_above_point_iff_has_falsum (phi : ClauseSet) (hp : Pure phi) :",
        "theorem pure_above_point_iff_has_falsum (phi : ClauseSet) (hp : True) :"
    ],
    "M11_pure_def_forbids_xx_instead": [
        "  c.head ≠ .atom .ident ∧ Atom.ident ∉ c.body\n",
        "  c.head ≠ .atom .ident ∧ Atom.xx ∉ c.body\n"
    ],
    "M12_decidable_extent_conjunction": [
        "    ClauseHolds r forcesSingleton ↔ ((∃ u v : α, u ≠ v) → Irrefl r) := by\n",
        "    ClauseHolds r forcesSingleton ↔ ((∃ u v : α, u ≠ v) ∧ Irrefl r) := by\n"
    ],
    "M13_converse_conclusion_irrefl_clause": [
        "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton :=\n",
        "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r irreflClause :=\n"
    ],
    "M14_bool_fixture_wrong_target": [
        "    (h : Holds r [irreflClause]) : ClauseHolds r forcesSingleton :=\n",
        "    (h : Holds r []) : ClauseHolds r forcesSingleton :=\n"
    ],
    "M15_full_models_pure_only_one_disjunct_swapped": [
        "    (hid : (∀ c ∈ phi, c.head ≠ .atom .ident) ∨ Subsingleton α) :\n",
        "    (hid : (∀ c ∈ phi, c.head ≠ .atom .xx) ∨ Subsingleton α) :\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class HornSoundnessTransferMutationTests(unittest.TestCase):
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
            path = tmp / "HornSoundnessTransferMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
