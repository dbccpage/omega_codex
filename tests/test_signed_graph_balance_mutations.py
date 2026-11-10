"""Statement mutations of SignedGraphBalance that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false (M1 only removes a hypothesis the proof uses: the
statement stays true classically, the proof needs the supplied paths). A mutation that still compiles means the theorem did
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
SOURCE = ROOT / "lean4/WitnessedDifference/SignedGraphBalance.lean"

MUTATIONS = {
    "M1_sufficiency_proof_needs_root_paths": [
        "    (hp : RootPaths es rt path) (hev : EvenClosed es) : ∃ α, Gauge es α := by",
        "    (hev : EvenClosed es) : ∃ α, Gauge es α := by"
    ],
    "M2_gauge_condition_negated": [
        "(α e.u ^^ α e.v) = e.c\ndef EvenClosed",
        "(α e.u ^^ α e.v) ≠ e.c\ndef EvenClosed"
    ],
    "M3_parity_uses_and": [
        "  | s :: t => s.e.c ^^ parity t",
        "  | s :: t => s.e.c && parity t"
    ],
    "M4_cycle_iff_wrong_parity": [
        "      ↔ xorAll l = false := by\n  constructor",
        "      ↔ xorAll l = true := by\n  constructor"
    ],
    "M5_triangle_bound_two": [
        "theorem tri_residual_ge_one : ∀ s0 s1 s2 : Bool, 1 ≤ resWt s0 s1 s2",
        "theorem tri_residual_ge_one : ∀ s0 s1 s2 : Bool, 2 ≤ resWt s0 s1 s2"
    ],
    "M6_minimiser_count_five": [
        "(allSpins.filter (fun s => resWt s.1 s.2.1 s.2.2 == 1)).length = 6",
        "(allSpins.filter (fun s => resWt s.1 s.2.1 s.2.2 == 1)).length = 5"
    ],
    "M7_tfi_sign_flipped": [
        "then -1 else 0",
        "then 1 else 0"
    ],
    "M8_running_example_label": [
        "{ u := 2, v := 0, c := false }]",
        "{ u := 2, v := 0, c := true }]"
    ],
    "M9_odd_walk_drops_odd": [
        "(hw : walkB a a w = true) (hodd : parity w = true) :",
        "(hw : walkB a a w = true) :"
    ],
    "M10_walk_parity_wrong_endpoint": [
        "parity w = (α a ^^ α b) := by",
        "parity w = (α a ^^ α a) := by"
    ],
    "M11_pfx_uses_and": [
        "  | x :: t, k + 1 => x ^^ pfx t k",
        "  | x :: t, k + 1 => x && pfx t k"
    ],
    "M12_attained_wrong_witness": [
        "theorem tri_residual_attained : resWt false true false = 1",
        "theorem tri_residual_attained : resWt false false false = 1"
    ],
    "M13_edge_loop_parity_drops_label": [
        "(parity (path e.u) ^^ (e.c ^^ parity (path e.v)))",
        "(parity (path e.u) ^^ parity (path e.v))"
    ],
    "M14_cycle_edges_label_flipped": [
        "c := l.getD i false })",
        "c := !l.getD i false })"
    ],
    "M17_certificate_loop_even": [
        "        parity (loop path e) = true := by",
        "        parity (loop path e) = false := by"
    ],
    "M18_minimiser_second_witness_wrong": [
        "resWt false true false = 1 ∧ resWt true false true = 1 ∧",
        "resWt false true false = 1 ∧ resWt true false true = 3 ∧"
    ],
    "M19_root_map_drops_edge_condition": [
        "  (∀ e ∈ es, rt e.u = rt e.v) ∧\n",
        "  True ∧\n"
    ],
    "M20_single_root_claim_wrong_graph": [
        "¬ RootPaths twoLoops (fun _ => r) path := by",
        "¬ RootPaths triRunning (fun _ => r) path := by"
    ],
    "M15_self_loop_even": [
        "def selfLoop : List Edge := [{ u := 0, v := 0, c := true }]",
        "def selfLoop : List Edge := [{ u := 0, v := 0, c := false }]"
    ],
    "M16_sufficiency_fixture_paths_ok": [
        "(fun v => parity ((fun _ => []) v)) := by\n  unfold Gauge\n  decide",
        "(fun v => parity ((fun _ => []) v)) := by\n  unfold Gauge\n  decide\n\ntheorem zz : True := by\n  have : Gauge [{ u := 0, v := 1, c := true }] (fun v => parity ((fun _ => []) v)) := by\n    unfold Gauge\n    decide\n  trivial"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SignedGraphBalanceMutationTests(unittest.TestCase):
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
            path = tmp / "SignedGraphBalanceMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
