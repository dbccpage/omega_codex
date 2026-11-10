"""Statement mutations of InvolutionCancellation that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/InvolutionCancellation.lean"

MUTATIONS = {
    "M1_drops_nodup": [
        '    (I : X → X) (L : List X) (hn : L.Nodup)\n    (hc : ∀ x, x ∈ L → I x ∈ L)\n    (hi : ∀ x, x ∈ L → I (I x) = x)\n    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by',
        '    (I : X → X) (L : List X)\n    (hc : ∀ x, x ∈ L → I x ∈ L)\n    (hi : ∀ x, x ∈ L → I (I x) = x)\n    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by'
    ],
    "M2_drops_closed": [
        '    (hc : ∀ x, x ∈ L → I x ∈ L)\n    (hi : ∀ x, x ∈ L → I (I x) = x)\n    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by',
        '    (hi : ∀ x, x ∈ L → I (I x) = x)\n    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by'
    ],
    "M3_drops_involutive": [
        '    (hi : ∀ x, x ∈ L → I (I x) = x)\n    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by',
        '    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by'
    ],
    "M4_sign_not_reversed": [
        '    (hs : ∀ x, x ∈ L → sigma (I x) = !sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by',
        '    (hs : ∀ x, x ∈ L → sigma (I x) = sigma x)\n    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by'
    ],
    "M5_drops_weight": [
        '    (hw : ∀ x, x ∈ L → w (I x) = w x) :\n    sumL (contrib sigma w) L = 0 := by',
        '    :\n    sumL (contrib sigma w) L = 0 := by'
    ],
    "M6_sum_nonzero": [
        '    sumL (contrib sigma w) L = 0 := by\n  have hneg',
        '    sumL (contrib sigma w) L = 1 := by\n  have hneg'
    ],
    "M7_survivors_drop_nonneg": [
        '    (hsurv : ∀ x, x ∈ S → 0 ≤ contrib sigma w x) :\n',
        '    :\n'
    ],
    "M8_survivors_strict": [
        '      ∧ 0 ≤ sumL (contrib sigma w) (P ++ S) := by\n  have h0',
        '      ∧ 0 < sumL (contrib sigma w) (P ++ S) := by\n  have h0'
    ],
    "M9_sgn_false_plus": [
        '  | false => -1\n',
        '  | false => 1\n'
    ],
    "M10_gate_drops_reversal": [
        ' &&\n    decide (sigma (I x) ≠ sigma x) && decide',
        ' &&\n    decide (sigma (I x) = sigma x) && decide'
    ],
    "M11_pns_total": [
        '    ∧ sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) = 2 := by',
        '    ∧ sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) = 3 := by'
    ],
    "M12_identity_accepted": [
        '    pairingOk pnsSign pnsWeight (fun x => x) [0, 1] = false := by',
        '    pairingOk pnsSign pnsWeight (fun x => x) [0, 1] = true := by'
    ],
    "M13_triple_total": [
        '    sumL (contrib tmSign tmWeight) [0, 1, 2] = 0 := by',
        '    sumL (contrib tmSign tmWeight) [0, 1, 2] = 2 := by'
    ],
    "M14_triple_weight_changed": [
        '  | 0 => 2\n  | _ => 1\n\n/-- A self-map',
        '  | 0 => 1\n  | _ => 1\n\n/-- A self-map'
    ],
    "M15_closed_fixture_sum": [
        '    ∧ sumL (contrib altSign unitW) [0] = 1 := by',
        '    ∧ sumL (contrib altSign unitW) [0] = 0 := by'
    ],
    "M16_dup_fixture_nodup": [
        '    ¬ [0, 1, 0].Nodup\n',
        '    ¬ [0, 1, 2].Nodup\n'
    ],
    "M17_not_fixed_hyp_flipped": [
        '    (h : sigma (I x) = !sigma x) : I x ≠ x := by',
        '    (h : sigma (I x) = sigma x) : I x ≠ x := by'
    ],
    "M18_no_pairing_drops_sign_law": [
        '      ∧ (∀ x : Fin 3, tmSign (img a b c x) = !tmSign x)\n      ∧ (∀ x : Fin 3, tmWeight (img a b c x) = tmWeight x)) := by\n  decide\n\n/-- Membership',
        '      ∧ (∀ x : Fin 3, tmWeight (img a b c x) = tmWeight x)) := by\n  decide\n\n/-- Membership'
    ],
    "M19_pns_survivors_negative": [
        '      ∧ 0 ≤ sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) := by',
        '      ∧ sumL (contrib pnsSign pnsWeight) ([0, 1] ++ [2]) < 0 := by'
    ],
    "M20_gate_drops_nodup": [
        '  decide L.Nodup && pairingLawsOk sigma w I L',
        '  true && pairingLawsOk sigma w I L'
    ],
    "M21_partial_certificate_weaker_survivors": [
        '→ 0 ≤ contrib tmSign tmWeight x)) := by\n  decide\n\nend',
        '→ -1 ≤ contrib tmSign tmWeight x)) := by\n  decide\n\nend'
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class InvolutionCancellationMutationTests(unittest.TestCase):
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
            path = tmp / "InvolutionCancellationMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
