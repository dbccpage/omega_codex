"""Statement mutations of StakeDemandInertia that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a
stated fact becomes false. A mutation that still compiles means the module did not carry
the content it claims. Gated like the other real-Lean mutation tests. The module imports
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
SOURCE = ROOT / "lean4/WitnessedDifference/StakeDemandInertia.lean"

MUTATIONS = {
    "M1_locality_wrong_pair": [
        "    (h : S i j = S' i j) : Demand S r i j ↔ Demand S' r i j := by\n",
        "    (h : S i j = S' j i) : Demand S r i j ↔ Demand S' r i j := by\n"
    ],
    "M2_datum_made_inert": [
        "  | .admitForm _ => True\n  | _ => False\n",
        "  | .admitForm _ => True\n  | .admitDatum => True\n  | _ => False\n"
    ],
    "M3_new_form_bound_off_by_one": [
        "    (hf : r.forms.length ≤ f) : ¬ derivableRung r (f, args) := by\n",
        "    (hf : r.forms.length ≤ f + 1) : ¬ derivableRung r (f, args) := by\n"
    ],
    "M4_no_insts_label_same": [
        "Demand S r i j ↔ S i j = .apart := by\n",
        "Demand S r i j ↔ S i j = .same := by\n"
    ],
    "M5_no_forms_weakened_to_one_form": [
        "theorem apart_demand_of_no_forms {S : Stake} {r : RungRegime} (hf : r.forms = [])\n",
        "theorem apart_demand_of_no_forms {S : Stake} {r : RungRegime} (hf : r.forms.length ≤ 1)\n"
    ],
    "M6_datum_fixture_demand_before": [
        "    ¬ Demand allApartStake ⟨1, [], [], [], []⟩ 0 1 ∧\n",
        "    Demand allApartStake ⟨1, [], [], [], []⟩ 0 1 ∧\n"
    ],
    "M7_rule_fixture_wrong_rule_table": [
        '    Demand allApartStake ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 := by\n',
        '    ¬ Demand allApartStake ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 := by\n'
    ],
    "M8_inst_fixture_wrong_instance": [
        '    Demand allApartStake ⟨2, [1], [], [], []⟩ 0 1 ∧\n',
        '    ¬ Demand allApartStake ⟨2, [1], [], [], []⟩ 0 1 ∧\n'
    ],
    "M9_first_index_one": [
        "(hf : IsFirstDemandIndex (DemandAt S base h) n k) : k = 0 ∧ HasDemand S base := by\n",
        "(hf : IsFirstDemandIndex (DemandAt S base h) n k) : k = 1 ∧ HasDemand S base := by\n"
    ],
    "M10_datum_run_index_one": [
        "(DemandAt allApartStake genesisRegime [.admitDatum, .admitDatum]) 2 2 := by\n",
        "(DemandAt allApartStake genesisRegime [.admitDatum, .admitDatum]) 2 1 := by\n"
    ],
    "M11_needs_wf_wrong_form_table": [
        '    ¬ wf strayInstance ∧\n    stepRung',
        '    wf strayInstance ∧\n    stepRung'
    ],
    "M12_locality_instance_both_demand": [
        "    (Demand allApartStake baseR2F 1 2 ∧ ¬ Demand S' baseR2F 1 2) := by\n",
        "    (Demand allApartStake baseR2F 1 2 ∧ Demand S' baseR2F 1 2) := by\n"
    ],
    "M13_fixture_with_insts_is_demand": [
        "    ¬ Demand allApartStake twoPoint 0 1 := by\n",
        "    Demand allApartStake twoPoint 0 1 := by\n"
    ],
    "M14_replay_drops_wf_hypothesis": [
        "(∀ e ∈ h, InertEvent e) → wf b → replayRung h b = some r →\n",
        "(∀ e ∈ h, InertEvent e) → replayRung h b = some r →\n"
    ],
    "M15_samecore_drops_rules": [
        'r.data = s.data ∧ r.forms = s.forms ∧ r.insts = s.insts ∧ r.rules = s.rules',
        'r.data = s.data ∧ r.forms = s.forms ∧ r.insts = s.insts'
    ],
    "M16_demandAt_drops_reachability": [
        'DemandAt S base h k ↔ (∃ r, stateAt h base k = some r) ∧ HasDemand S base',
        'DemandAt S base h k ↔ HasDemand S base'
    ],
    "M17_bool_reading_false": [
        'demandAtPairBool S r i j = true ↔ Demand S r i j',
        'demandAtPairBool S r i j = false ↔ Demand S r i j'
    ],
    "M18_no_first_index_k_not_successor": [
        '¬ IsFirstDemandIndex (DemandAt S base h) n (k + 1) := by',
        '¬ IsFirstDemandIndex (DemandAt S base h) n k := by'
    ],
    "M19_no_first_drops_wf": [
        '(hin : ∀ e ∈ h, InertEvent e) (hb : wf base) (n k : Nat) :',
        '(hin : ∀ e ∈ h, InertEvent e) (n k : Nat) :'
    ],
    "M20_addForm_flipped": [
        "separable { r with forms := r.forms ++ [a] } d d' ↔ separable r d d' := by\n  constructor",
        "separable { r with forms := r.forms ++ [a] } d d' ↔ ¬ separable r d d' := by\n  constructor"
    ],
    "M21_source_form_reached_demand": [
        '(i j : Nat) : ¬ Demand S r i j :=',
        '(i j : Nat) : Demand S r i j :='
    ],
    "M22_run_fixture_claims_wf": [
        '    (∀ e ∈ [RungEvent.admitForm 1], InertEvent e) ∧ ¬ wf strayInstance ∧',
        '    (∀ e ∈ [RungEvent.admitForm 1], InertEvent e) ∧ wf strayInstance ∧'
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class StakeDemandInertiaMutationTests(unittest.TestCase):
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
            path = tmp / "StakeDemandInertiaMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
