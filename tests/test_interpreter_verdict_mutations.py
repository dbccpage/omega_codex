"""Statement mutations of InterpreterVerdict that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false (or drops a needed hypothesis). A mutation
that still compiles means the module did not carry the content it claims. Gated like the
other real-Lean mutation tests. The module imports InternalMetatheory, PrimitiveDifference
and WitnessedDifference.LawfulDiagonal, so the mutants compile with plain `lean` against
the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/InterpreterVerdict.lean"

MUTATIONS = {
    "M1_verdict_reads_negated_guard": [
        "    quiescentB (interpStep k genesis (Event.require 0 0)) = k.guardRequire := by\n",
        "    quiescentB (interpStep k genesis (Event.require 0 0)) = !k.guardRequire := by\n"
    ],
    "M3_coded_member_against_itself": [
        "theorem coded_member_separated (m : ConstitutionDesc) :\n"
        "    quiescentB (interpStep (flipGuard m) genesis",
        "theorem coded_member_separated (m : ConstitutionDesc) :\n"
        "    quiescentB (interpStep m genesis"
    ],
    "M4_quiescent_difference_gives_support_equality": [
        "    supp u ≠ supp u' := by\n  intro hs\n",
        "    supp u = supp u' := by\n  intro hs\n"
    ],
    "M5_lawful_forces_guard_off": [
        "(interpStep k)) : k.guardRequire = true := by\n",
        "(interpStep k)) : k.guardRequire = false := by\n"
    ],
    "M6_unique_without_quotation": [
        "(hi : Interprets g) (hq : Quotes g)\n    (k : ConstitutionDesc) (u : World)",
        "(hi : Interprets g)\n    (k : ConstitutionDesc) (u : World)"
    ],
    "M7_cotrans_as_conjunction": [
        "  ∀ x y, r x y → ∀ z, r x z ∨ r z y\n",
        "  ∀ x y, r x y → ∀ z, r x z ∧ r z y\n"
    ],
    "M8_uncoded_separated_from_itself": [
        "theorem vsep_uncoded (m : ConstitutionDesc) : VSep (some m) none :=\n",
        "theorem vsep_uncoded (m : ConstitutionDesc) : VSep (some m) (some m) :=\n"
    ],
    "M9_dedup_flip_replaced_by_guard_flip": [
        "    ¬ VSep (some m) (some (flipDedup m)) := by\n",
        "    ¬ VSep (some m) (some (flipGuard m)) := by\n"
    ],
    "M10_uncoded_iff_at_the_same_code": [
        "        k ≠ m ∧ quiescentB (interpStep m u a) ≠ quiescentB (interpStep k u a) := by\n",
        "        k = m ∧ quiescentB (interpStep m u a) ≠ quiescentB (interpStep k u a) := by\n"
    ],
    "M11_require_guard_always_passes": [
        "  | .require i j => reqOkB u i j\n",
        "  | .require i j => true\n"
    ],
    "M12_wf_allows_self_requirement": [
        "  ∀ r ∈ u.reqs, r.1 ≠ r.2 ∧ r.1 < u.data.length ∧ r.2 < u.data.length\n",
        "  ∀ r ∈ u.reqs, r.1 = r.2 ∧ r.1 < u.data.length ∧ r.2 < u.data.length\n"
    ],
    "M13_acc_world_budget_zero": [
        "    budget := 1, augLicensed := true, notes := [] }\n\n/-- `accWorld` is kernel-reachable",
        "    budget := 0, augLicensed := true, notes := [] }\n\n/-- `accWorld` is kernel-reachable"
    ],
    "M14_accept_verdict_reads_wrong_bit": [
        "    quiescentB (interpStep k accWorld (Event.mark [0] 1)) = k.guardAccept := by\n",
        "    quiescentB (interpStep k accWorld (Event.mark [0] 1)) = k.guardRequire := by\n"
    ],
    "M15_wf_preserved_without_kernel_guard": [
        "    (hreq : ∀ i j, a = Event.require i j → k.guardRequire = true) :\n",
        "    (hreq : ∀ i j, a = Event.require i j → k.guardRequire = false) :\n"
    ],
    "M16_genesis_witness_accepted": [
        "theorem genesis_witness_rejected : reqOkB genesis 0 0 = false := by decide\n",
        "theorem genesis_witness_rejected : reqOkB genesis 0 0 = true := by decide\n"
    ],
    "M17_history_one_event_short": [
        "Event.setBudget 2,\n      Event.addView [0]] genesis = accWorld := by\n",
        "Event.setBudget 2] genesis = accWorld := by\n"
    ],
    "M20_flip_guard_is_identity": [
        "  { k with guardRequire := !k.guardRequire }\n",
        "  { k with guardRequire := k.guardRequire }\n"
    ],
    "M2_witness_code_chosen_before_step": [
        'theorem interp_not_step (f : World → Event → World) :\n    ∃ k : ConstitutionDesc,\n',
        'theorem interp_not_step :\n    ∃ k : ConstitutionDesc, ∀ f : World → Event → World,\n'
    ],
    "M18_wf_witness_code_chosen_before_step": [
        'theorem interp_not_step_wf (f : World → Event → World) :\n    ∃ k : ConstitutionDesc, WF',
        'theorem interp_not_step_wf :\n    ∃ k : ConstitutionDesc, ∀ f : World → Event → World, WF'
    ],
    "M19_lift_witness_chosen_before_step": [
        'theorem rstep_not_lift (f : World → Event → World) :\n    ∃ (z : RWorld) (a : Event), quiescentB',
        'theorem rstep_not_lift :\n    ∃ (z : RWorld) (a : Event), ∀ f : World → Event → World, quiescentB'
    ],
    "M21_obstruction_reads_guard_positively": [
        '(0, 0) = !k.guardRequire := by',
        '(0, 0) = k.guardRequire := by'
    ],
    "M22_wf_witness_code_not_flipped": [
        '  refine ⟨flipAccept m, accWorld, Event.mark [0] 1, accWorld_wf, accWorld_outputs_wf m,\n    accWorld_outputs_wf _, ?_⟩\n  rw [quiescent_reads_accept, quiescent_reads_accept]\n  show m.guardAccept ≠ (!m.guardAccept)',
        '  refine ⟨m, accWorld, Event.mark [0] 1, accWorld_wf, accWorld_outputs_wf m,\n    accWorld_outputs_wf _, ?_⟩\n  rw [quiescent_reads_accept, quiescent_reads_accept]\n  show m.guardAccept ≠ (m.guardAccept)'
    ],
    "M23_kernel_lawful_for_dedup_off": [
        'Lawful (interpStep kernelDesc) := by\n  intro u a\n  rw [interp_describe]',
        'Lawful (interpStep { kernelDesc with dedupAdmit := false }) := by\n  intro u a\n  rw [interp_describe]'
    ],
    "M24_trajectory_from_flipped_code": [
        'as.foldl (meaning (some m)) (m, u) = as.foldl (meaning none) (m, u) := by',
        'as.foldl (meaning (some m)) (flipGuard m, u) = as.foldl (meaning none) (flipGuard m, u) := by'
    ],
    "M25_needs_guard_where_guards_pass": [
        '      k ≠ m ∧ guardsPass u a = false ∧',
        '      k ≠ m ∧ guardsPass u a = true ∧'
    ],
    "M26_unguarded_outcome_is_wf": [
        '    ¬ WF (interpStep k genesis (Event.require 0 0)) := by',
        '    WF (interpStep k genesis (Event.require 0 0)) := by'
    ],
    "M27_support_equal_to_step": [
        '∃ (k : ConstitutionDesc) (u : World) (a : Event), supp (interpStep k u a) ≠ supp (f u a) := by',
        '∃ (k : ConstitutionDesc) (u : World) (a : Event), supp (interpStep k u a) = supp (f u a) := by'
    ],
    "M28_quotation_fixture_both_quote": [
        'theorem interprets_alone_not_unique : Interprets gI ∧ ¬ Quotes gI ∧ gI ≠ rstep := by',
        'theorem interprets_alone_not_unique : Interprets gI ∧ Quotes gI ∧ gI ≠ rstep := by'
    ],
    "M29_collapse_to_plain_irrefl_target": [
        '    (hq : q (some m) = q none) : FidelityObstruction Irrefl VSep q :=',
        '    (hq : q (some m) = q none) : FidelityObstruction Irrefl VSep (fun x => x) :='
    ],
    "M30_lift_interprets": [
        'theorem liftStep_not_interprets (f : World → Event → World) : ¬ Interprets (liftStep f) := by',
        'theorem liftStep_not_interprets (f : World → Event → World) : Interprets (liftStep f) := by'
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class InterpreterVerdictMutationTests(unittest.TestCase):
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
            path = tmp / "InterpreterVerdictMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
