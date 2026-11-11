"""Statement mutations of TuringRewriting that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports Computation.Rewriting, resolved through LEAN_PATH, so the
library build must exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/TuringRewriting.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_right_end_rule_drops_blank": [
        "Rules M [.st q, .sym a, .rend] [.sym a, .st q', .sym default, .rend]",
        "Rules M [.st q, .sym a, .rend] [.sym a, .st q', .rend]"
    ],
    "M2_left_end_rule_drops_marker": [
        "Rules M [.lend, .st q, .sym a] [.lend, .st q', .sym default, .sym a]",
        "Rules M [.lend, .st q, .sym a] [.st q', .sym default, .sym a]"
    ],
    "M3_step_move_right_forgets_cell": [
        "  | some (q', .moveRight) => some ⟨q', c.right.headD default, c.head :: c.left, c.right.tail⟩",
        "  | some (q', .moveRight) => some ⟨q', c.right.headD default, c.left, c.right.tail⟩"
    ],
    "M4_blank_eq_leading_blanks": [
        "  ∃ n m, l ++ List.replicate n default = l' ++ List.replicate m default",
        "  ∃ n m, List.replicate n default ++ l = List.replicate m default ++ l'"
    ],
    "M5_rep_unique_exact_equality": [
        "    CfgEq c c' := by\n  obtain ⟨d, hd, rfl⟩ := h\n  obtain ⟨d', hd', hw⟩ := h'",
        "    c = c' := by\n  obtain ⟨d, hd, rfl⟩ := h\n  obtain ⟨d', hd', hw⟩ := h'"
    ],
    "M6_step_bwd_lands_on_same_configuration": [
        "    ∃ c', step M c = some c' ∧ Rep c' w' := by",
        "    ∃ c', step M c = some c' ∧ Rep c w' := by"
    ],
    "M7_halts_iff_rep_trivialised": [
        "theorem halts_iff {M : Machine Γ Λ} {c : Cfg Γ Λ} {w : List (Sym Γ Λ)} (hr : Rep c w) :",
        "theorem halts_iff {M : Machine Γ Λ} {c : Cfg Γ Λ} {w : List (Sym Γ Λ)} (hr : True) :"
    ],
    "M8_mark_count_off_by_one": [
        "    (allMarks gs qs).length = gs.length + qs.length + 2 := by",
        "    (allMarks gs qs).length = gs.length + qs.length + 1 := by"
    ],
    "M9_rule_list_complete_drops_symbol_cover": [
        "    (hg : ∀ a, a ∈ gs) (hq : ∀ q, q ∈ qs) {l r : List (Sym Γ Λ)} (h : Rules M l r) :",
        "    (hq : ∀ q, q ∈ qs) {l r : List (Sym Γ Λ)} (h : Rules M l r) :"
    ],
    "M10_runner_word_length_off_by_one": [
        "theorem runnerWord_length (n : Nat) : (cfgWord (runnerCfg n)).length = n + 4 := by",
        "theorem runnerWord_length (n : Nat) : (cfgWord (runnerCfg n)).length = n + 3 := by"
    ],
    "M11_runner_bounded_claim": [
        "theorem runner_not_reachBounded (L : Nat) :\n    ¬ ReachBounded",
        "theorem runner_not_reachBounded (L : Nat) :\n    ReachBounded"
    ],
    "M12_write_one_wrong_target": [
        "    Reach (Rules writeOne) (cfgWord ⟨false, false, [], []⟩) (cfgWord ⟨true, true, [], []⟩) ∧",
        "    Reach (Rules writeOne) (cfgWord ⟨false, false, [], []⟩) (cfgWord ⟨true, false, [], []⟩) ∧"
    ],
    "M13_runner_halts_claim": [
        "theorem runner_never_halts (c : Cfg Bool Unit) : ¬ Halts runner c := by",
        "theorem runner_never_halts (c : Cfg Bool Unit) : Halts runner c := by"
    ],
    "M14_irreducible_iff_some": [
        "    (hr : Rep c w) : Irreducible (Rules M) w ↔ step M c = none := by",
        "    (hr : Rep c w) : Irreducible (Rules M) w ↔ step M c ≠ none := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TuringRewritingMutationTests(unittest.TestCase):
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
            path = tmp / "TuringRewritingMutant.lean"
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
