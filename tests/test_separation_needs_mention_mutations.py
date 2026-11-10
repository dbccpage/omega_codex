"""Statement mutations of SeparationNeedsMention that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a stated
fact becomes false (a dropped hypothesis, a weakened conclusion, a wrong witness). A mutation
that still compiles means the module did not carry the content it claims. Gated like the
other real-Lean mutation tests. The module imports RungIso, so the mutants compile with
plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/SeparationNeedsMention.lean"

MUTATIONS = {
    "M1_main_drops_wf": [
        "    ∀ {r r' : RungRegime} {d d' : Nat}, wf r → replayRung h r = some r' →\n",
        "    ∀ {r r' : RungRegime} {d d' : Nat}, replayRung h r = some r' →\n"
    ],
    "M2_main_mentions_only_first_datum": [
        "      ∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args) := by\n"
        "  induction h with\n  | nil =>\n    intro r r' d d' _ hrep hc hs\n",
        "      ∃ f args, RungEvent.admitInst f args ∈ h ∧ d ∈ args := by\n"
        "  induction h with\n  | nil =>\n    intro r r' d d' _ hrep hc hs\n"
    ],
    "M3_step_keep_allows_instances": [
        "(hwf : wf r) (hi : ∀ f args, e ≠ .admitInst f args)\n"
        "    (h : stepRung r e = some r') (hc : collapsed r d d') : collapsed r' d d' := by\n",
        "(hwf : wf r)\n"
        "    (h : stepRung r e = some r') (hc : collapsed r d d') : collapsed r' d d' := by\n"
    ],
    "M4_unmentioned_without_hypothesis": [
        "{args : List Nat} {d : Nat} (hh : none ∈ c.slots) (hd : d ∉ args) :\n",
        "{args : List Nat} {d : Nat} (hh : none ∈ c.slots) :\n"
    ],
    "M5_moved_pairs_drops_rule_hypothesis": [
        "    (hr : ∀ g, RungEvent.admitRuleAll g ∉ h)\n",
        ""
    ],
    "M6_one_inst_second_pair_not_moved": [
        "      separable ⟨3, [1], [(0, [0])], [], []⟩ 0 2 :=\n",
        "      separable ⟨3, [1], [(0, [0])], [], []⟩ 0 0 :=\n"
    ],
    "M7_response_wrong_pair_separable": [
        "      separable ⟨3, [1], [(0, [2])], [], []⟩ 0 2 ∧\n",
        "      separable ⟨3, [1], [(0, [2])], [], []⟩ 0 1 ∧\n"
    ],
    "M8_response_wrong_pair_collapsed": [
        "      collapsed ⟨3, [1], [(0, [2]), (0, [0])], [], []⟩ 0 2 := by\n",
        "      collapsed ⟨3, [1], [(0, [2]), (0, [0])], [], []⟩ 0 1 := by\n"
    ],
    "M9_stray_base_is_wf": [
        "    ¬ wf strayBase ∧ collapsed strayBase 0 1 ∧\n",
        "    wf strayBase ∧ collapsed strayBase 0 1 ∧\n"
    ],
    "M10_stray_instance_mentions_pair": [
        "def strayBase : RungRegime := ⟨2, [2], [(0, [0, 2])], [], []⟩\n",
        "def strayBase : RungRegime := ⟨2, [2], [(0, [0, 1])], [], []⟩\n"
    ],
    "M11_rule_fixture_stays_separable": [
        "      collapsed ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 ∧\n",
        "      separable ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 ∧\n"
    ],
    "M13_reverse_drops_rule_alternative": [
        "      (∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)) ∨\n"
        "        ∃ g, RungEvent.admitRuleAll g ∈ h := by\n",
        "      (∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)) := by\n"
    ],
    "M14_separable_keep_allows_rules": [
        "(hi : ∀ f args, e ≠ .admitInst f args) (hr : ∀ g, e ≠ .admitRuleAll g)\n",
        "(hi : ∀ f args, e ≠ .admitInst f args)\n"
    ],
    "M15_separable_unmentioned_one_datum": [
        "(hd : d ∉ args)\n    (hd' : d' ∉ args) : separable r' d d' ↔ separable r d d' := by\n",
        "(hd : d ∉ args) : separable r' d d' ↔ separable r d d' := by\n"
    ],
    "M16_collapsed_unmentioned_one_datum": [
        "(hd : d ∉ args)\n    (hd' : d' ∉ args) : collapsed r' d d' ↔ collapsed r d d' :=\n",
        "(hd : d ∉ args) : collapsed r' d d' ↔ collapsed r d d' :=\n"
    ],
    "M12_instance_fixture_wrong_datum": [
        "      (0 ∈ args ∨ 1 ∈ args) := by\n",
        "      (2 ∈ args ∨ 3 ∈ args) := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SeparationNeedsMentionMutationTests(unittest.TestCase):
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
            path = tmp / "SeparationNeedsMentionMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
