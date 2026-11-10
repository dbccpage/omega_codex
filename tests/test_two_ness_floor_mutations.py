"""Statement mutations of TwoNessFloor that must fail to compile.

Each mutation changes one theorem statement, one fixture or one dropped hypothesis so that a
stated fact becomes false. A mutation that still compiles means the module did not carry the
content it claims. Gated like the other real-Lean mutation tests. The module imports
RungIso, so the mutants compile with plain `lean` against the built library
(`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/TwoNessFloor.lean"

MUTATIONS = {
    "M1_floor_five": [
        "(ht : HoldsTwo t) : 4 ≤ h.length := by\n",
        "(ht : HoldsTwo t) : 5 ≤ h.length := by\n"
    ],
    "M2_attained_in_three": [
        "    twoNessFromEmpty4.length = 4 ∧\n    replayRung twoNessFromEmpty4 genesisRegime",
        "    twoNessFromEmpty4.length = 3 ∧\n    replayRung twoNessFromEmpty4 genesisRegime"
    ],
    "M3_parts_three_data": [
        "    2 ≤ r.data ∧ 1 ≤ r.forms.length ∧ 1 ≤ r.insts.length := by\n  obtain",
        "    3 ≤ r.data ∧ 1 ≤ r.forms.length ∧ 1 ≤ r.insts.length := by\n  obtain"
    ],
    "M4_step_parts_no_increase": [
        "    parts r' ≤ parts r + 1 :=\n  (step_counts_le h).1",
        "    parts r' ≤ parts r :=\n  (step_counts_le h).1"
    ],
    "M5_floor_from_R2L_three": [
        "(hr : replayRung h baseR2L = some t) (ht : HoldsTwo t) : 2 ≤ h.length := by",
        "(hr : replayRung h baseR2L = some t) (ht : HoldsTwo t) : 3 ≤ h.length := by"
    ],
    "M6_keep_without_exclusion_of_inst": [
        "(hs : stepRung r e = some r') (hI : ∀ f args, e ≠ .admitInst f args)\n    (hR",
        "(hs : stepRung r e = some r')\n    (hR"
    ],
    "M7_lost_by_inst_wrong_event": [
        "∃ r', stepRung twoPoint (.admitInst 0 [1]) = some r' ∧ ¬ HoldsTwo r' := by",
        "∃ r', stepRung twoPoint (.admitInst 0 [0]) = some r' ∧ ¬ HoldsTwo r' := by"
    ],
    "M8_rule_loss_two_forms": [
        "theorem twoness_lost_by_rule_single_form {r r' : RungRegime} (hf : r.forms.length = 1)",
        "theorem twoness_lost_by_rule_single_form {r r' : RungRegime} (hf : r.forms.length = 2)"
    ],
    "M9_rule_fixture_instance_on_covered_form": [
        "refine ⟨⟨2, [1, 1], [(1, [0])], [], []⟩, ⟨2, [1, 1], [(1, [0])], [0], []⟩,",
        "refine ⟨⟨2, [1, 1], [(0, [0])], [], []⟩, ⟨2, [1, 1], [(0, [0])], [0], []⟩,"
    ],
    "M10_reps_fixture_no_datum": [
        "    Reps (⟨1, [], [], [], []⟩ : RungRegime) [0] ∧",
        "    Reps (⟨0, [], [], [], []⟩ : RungRegime) [0] ∧"
    ],
    "M11_reps_of_no_insts_zero_data": [
        "theorem reps_of_no_insts {r : RungRegime} (hi : r.insts = []) (hd : 0 < r.data) :",
        "theorem reps_of_no_insts {r : RungRegime} (hi : r.insts = []) (hd : 0 ≤ r.data) :"
    ],
    "M12_reps_iso_longer": [
        "    Reps s (l.map σ.dmap) ∧ (l.map σ.dmap).length = l.length := by",
        "    Reps s (l.map σ.dmap) ∧ (l.map σ.dmap).length = l.length + 1 := by"
    ],
    "M13_reps_one_entry_suffices": [
        "    (hl : 2 ≤ l.length) : HoldsTwo r := by",
        "    (hl : 1 ≤ l.length) : HoldsTwo r := by"
    ],
    "M14_r2l_attained_wrong_requirement": [
        "replayRung twoNessFromR2L2 baseR2L = some ⟨2, [1], [(0, [0])], [], [(0, 1)]⟩ ∧",
        "replayRung twoNessFromR2L2 baseR2L = some ⟨2, [1], [(0, [0])], [], [(1, 2)]⟩ ∧"
    ],
    "M15_floor_from_base_three": [
        "(hr : replayRung h b = some t) (ht : HoldsTwo t) : 2 ≤ formInst b + h.length := by",
        "(hr : replayRung h b = some t) (ht : HoldsTwo t) : 3 ≤ formInst b + h.length := by"
    ],
    "M17_bool_floor_five": [
        "(hb : holdsTwoBool t = true) : 4 ≤ h.length :=",
        "(hb : holdsTwoBool t = true) : 5 ≤ h.length :="
    ],
    "M18_bool_implies_prop_without_wf": [
        "theorem holdsTwoBool_to_holdsTwo {r : RungRegime} (hw : wf r) (hb",
        "theorem holdsTwoBool_to_holdsTwo {r : RungRegime} (hw : True) (hb"
    ],
    "M19_wf_fixture_bool_true": [
        "wf binaryForm ∧ HoldsTwo binaryForm ∧ holdsTwoBool binaryForm = false :=",
        "wf binaryForm ∧ HoldsTwo binaryForm ∧ holdsTwoBool binaryForm = true :="
    ],
    "M20_non_wf_fixture_bool_false": [
        "¬ wf unaryOnBinary ∧ holdsTwoBool unaryOnBinary = true ∧",
        "¬ wf unaryOnBinary ∧ holdsTwoBool unaryOnBinary = false ∧"
    ],
    "M21_floor_from_R2F_three": [
        "(hr : replayRung h baseR2F = some t) (ht : HoldsTwo t) : 2 ≤ h.length := by",
        "(hr : replayRung h baseR2F = some t) (ht : HoldsTwo t) : 3 ≤ h.length := by"
    ],
    "M22_extend_data_shrinks": [
        "theorem holdsTwo_extend {r r' : RungRegime} (hd : r.data ≤ r'.data)",
        "theorem holdsTwo_extend {r r' : RungRegime} (hd : r'.data ≤ r.data)"
    ],
    "M23_replay_parts_no_increase": [
        "    (hr : replayRung h b = some t) : parts t ≤ parts b + h.length :=",
        "    (hr : replayRung h b = some t) : parts t ≤ parts b :="
    ],
    "M24_replay_formInst_no_increase": [
        "    (hr : replayRung h b = some t) : formInst t ≤ formInst b + h.length :=",
        "    (hr : replayRung h b = some t) : formInst t ≤ formInst b :="
    ],
    "M25_base_history_accepted": [
        "    replayRung twoNessFromR2L2 genesisRegime = none := by",
        "    (replayRung twoNessFromR2L2 genesisRegime).isSome = true := by"
    ],
    "M26_r2f_attained_wrong_data": [
        "replayRung twoNessFromR2L2 baseR2F = some ⟨3, [1], [(0, [0])], [], [(1, 2)]⟩ ∧",
        "replayRung twoNessFromR2L2 baseR2F = some ⟨2, [1], [(0, [0])], [], [(1, 2)]⟩ ∧"
    ],
    "M27_unary_regime_holds_two": [
        "    holdsTwoBool unaryOnBinary = true ∧ ¬ HoldsTwo unaryOnBinary := by",
        "    holdsTwoBool unaryOnBinary = true ∧ HoldsTwo unaryOnBinary := by"
    ],
    "M16_no_twoness_weakened": [
        "theorem no_twoness_without_insts {r : RungRegime} (hi : r.insts = []) : ¬ HoldsTwo r := by",
        "theorem no_twoness_without_insts {r : RungRegime} (hi : r.insts.length ≤ 1) : ¬ HoldsTwo r := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TwoNessFloorMutationTests(unittest.TestCase):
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
            path = tmp / "TwoNessFloorMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
