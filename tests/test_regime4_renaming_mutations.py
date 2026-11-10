"""Statement mutations of Regime4Renaming that must fail to compile.

Each mutation changes a theorem statement, a definition or a fixture so that the claim becomes
false. A mutation that still compiles means the theorem did not carry the content it claims.
Gated like the other real-Lean mutation tests: the module imports MinimalSeparation, so the
mutants compile with plain `lean` against the built library (LEAN_PATH=.lake/build/lib/lean).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Regime4Renaming.lean"

MUTATIONS = {
    "M1_non_injective_original_collapses": [
        "      ¬ collapsed4 markedDatum4 0 1 := by\n",
        "      collapsed4 markedDatum4 0 1 := by\n"
    ],
    "M2_least_pair_wrong_value": [
        "    leastCollapsedPair4 regime4Least = some (0, 1) ∧\n",
        "    leastCollapsedPair4 regime4Least = some (0, 2) ∧\n"
    ],
    "M3_unordered_requirement_made_ordered": [
        "def unorderedReqs4 : Regime4 := ⟨2, [1], [], [(1, 0)]⟩\n",
        "def unorderedReqs4 : Regime4 := ⟨2, [1], [], [(0, 1)]⟩\n"
    ],
    "M4_collapse_transport_datum_dropped": [
        "    collapsed4 s (h.dmap d) (h.dmap d') ↔ collapsed4 r d d' := by\n",
        "    collapsed4 s (h.dmap d) (h.dmap d) ↔ collapsed4 r d d' := by\n"
    ],
    "M5_separable_transport_datum_dropped": [
        "    separable4 s (h.dmap d) (h.dmap d') ↔ separable4 r d d' := by\n",
        "    separable4 s (h.dmap d) (h.dmap d) ↔ separable4 r d d' := by\n"
    ],
    "M6_double_transposition_not_bijective": [
        "  if x = 0 then 2 else if x = 1 then 3 else if x = 2 then 0 else if x = 3 then 1 else x\n",
        "  if x = 0 then 2 else if x = 1 then 2 else if x = 2 then 0 else if x = 3 then 1 else x\n"
    ],
    "M7_padding_not_identity_above": [
        "def padF4 (n : Nat) (f : Nat → Nat) (x : Nat) : Nat := if x < n then f x else x\n",
        "def padF4 (n : Nat) (f : Nat → Nat) (x : Nat) : Nat := if x < n then f x else f x\n"
    ],
    "M8_step_guard_separable_not_collapsed": [
        "  i < r.data ∧ j < r.data ∧ collapsed4 r i j ∧ applyDelta4 r δ = some s ∧\n",
        "  i < r.data ∧ j < r.data ∧ separable4 r i j ∧ applyDelta4 r δ = some s ∧\n"
    ],
    "M9_renaming_drops_requirements": [
        "  { r with insts := r.insts.map (mapInst4 f), reqs := r.reqs.map (mapReq4 f) }\n",
        "  { r with insts := r.insts.map (mapInst4 f) }\n"
    ],
    "M11_countermodel_child_ordered": [
        "def childUnordered4 : Regime4 := ⟨2, [1], [(0, [0])], [(1, 0)]⟩\n",
        "def childUnordered4 : Regime4 := ⟨2, [1], [(0, [0])], [(0, 1)]⟩\n"
    ],
    "M12_bound_fixture_in_range": [
        "    collapsed4 U1_4 0 5 ∧ ¬ collapsed4 U0_4 (iso4Odd.dmap 0) (iso4Odd.dmap 5) := by\n",
        "    collapsed4 U1_4 0 1 ∧ ¬ collapsed4 U0_4 (iso4Odd.dmap 0) (iso4Odd.dmap 1) := by\n"
    ],
    "M10_datum_renaming_theorem_pair_collapsed": [
        "    collapsed4 (mapData4 σ.f r) (σ.f d) (σ.f d') ↔ collapsed4 r d d' := by\n",
        "    collapsed4 (mapData4 σ.f r) (σ.f d) (σ.f d) ↔ collapsed4 r d d' := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class Regime4RenamingMutationTests(unittest.TestCase):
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
            path = tmp / "Regime4RenamingMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
