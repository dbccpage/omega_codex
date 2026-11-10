"""Statement mutations of TseitinParity that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ContextParityCertificates; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/TseitinParity.lean"

MUTATIONS = {
    "M1_odd_unsat_drops_wellformed": [
        "(hw : WF n es) (ho : chargeSum n ch % 2 = 1) : ¬ Sat n es ch := by",
        "(ho : chargeSum n ch % 2 = 1) : ¬ Sat n es ch := by"
    ],
    "M2_odd_unsat_even_charge": [
        "(hw : WF n es) (ho : chargeSum n ch % 2 = 1) : ¬ Sat n es ch := by",
        "(hw : WF n es) (ho : chargeSum n ch % 2 = 0) : ¬ Sat n es ch := by"
    ],
    "M3_incidence_counts_one_endpoint": [
        "(if a = v then [k] else []) ++ (if b = v then [k] else []) ++ incAux",
        "(if a = v then [k] else []) ++ (if a = v then [k] else []) ++ incAux"
    ],
    "M4_c4_even_witness_wrong": [
        "fun k => k == 0, by decide",
        "fun k => k == 2, by decide"
    ],
    "M5_c5_even_witness_wrong": [
        "k == 0 || k == 1",
        "k == 0"
    ],
    "M6_disconnected_graph_connected": [
        "(2, 0), (3, 4), (4, 5), (5, 3)]",
        "(2, 0), (3, 0), (4, 5), (5, 3)]"
    ],
    "M7_out_of_range_made_wellformed": [
        "¬ WF 2 [(0, 5)]",
        "¬ WF 6 [(0, 5)]"
    ],
    "M8_edge_value_two": [
        "def val (x : Nat → Bool) (k : Nat) : Nat := if x k then 1 else 0",
        "def val (x : Nat → Bool) (k : Nat) : Nat := if x k then 2 else 0"
    ],
    "M9_charge_reader_flipped": [
        "l.getD v 0 == 1",
        "l.getD v 0 == 0"
    ],
    "M10_head_count_one": [
        "= if k = j then 2 else 0 := by",
        "= if k = j then 1 else 0 := by"
    ],
    "M11_wellformed_one_endpoint": [
        "p.1 < n ∧ p.2 < n",
        "p.1 < n"
    ],
    "M12_xor_handshake_true": [
        "(fun acc v => xor acc (ctxSum (val x) (incAux v 0 es) % 2 == 1)) false = false := by",
        "(fun acc v => xor acc (ctxSum (val x) (incAux v 0 es) % 2 == 1)) false = true := by"
    ],
    "M13_c3_odd_made_even": [
        "¬ Sat 3 c3 (chargeOf [1, 0, 0])",
        "¬ Sat 3 c3 (chargeOf [1, 1, 0])"
    ],
    "M14_self_loop_even_charge": [
        "Sat 1 [(0, 0)] (chargeOf [1])",
        "Sat 1 [(0, 0)] (chargeOf [0])"
    ],
    "M15_allEven_drops_wellformed": [
        "theorem incidence_allEven (n : Nat) (es : List (Nat × Nat)) (hw : WF n es) :",
        "theorem incidence_allEven (n : Nat) (es : List (Nat × Nat)) :"
    ],
    "M16_total_even_drops_wellformed": [
        "theorem handshake_total_even (n : Nat) (es : List (Nat × Nat)) (hw : WF n es)\n",
        "theorem handshake_total_even (n : Nat) (es : List (Nat × Nat))\n"
    ],
    "M17_total_even_odd": [
        "(incAux v 0 es))).sum % 2 = 0 := by\n  have h := total_even",
        "(incAux v 0 es))).sum % 2 = 1 := by\n  have h := total_even"
    ],
    "M18_c3_even_witness_wrong": [
        "Sat 3 c3 (chargeOf [0, 0, 0]) :=\n  ⟨fun _ => false",
        "Sat 3 c3 (chargeOf [0, 0, 0]) :=\n  ⟨fun k => k == 0"
    ],
    "M19_k4_even_witness_wrong": [
        "Sat 4 k4 (chargeOf [0, 0, 0, 0]) :=\n  ⟨fun _ => false",
        "Sat 4 k4 (chargeOf [0, 0, 0, 0]) :=\n  ⟨fun k => k == 0"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TseitinParityMutationTests(unittest.TestCase):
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
            path = tmp / "TseitinParityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
