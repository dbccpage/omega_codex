"""Statement mutations of WalkTransportCovariance that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports NaturalSectionHolonomy; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/WalkTransportCovariance.lean"

MUTATIONS = {
    "M1_composite_reverse_order": [
        "| _, _, .cons h w, x => composite t w (t _ _ h x)",
        "| _, _, .cons h w, x => t _ _ h (composite t w x)"
    ],
    "M2_regauge_wrong_ends": [
        "fun a b h x => gf b (t a b h (gb a x))",
        "fun a b h x => gf a (t a b h (gb b x))"
    ],
    "M3_conjugation_inverse_swapped": [
        "composite (regaugeT gf gb t) w x = gf c (composite t w (gb a x)) := by",
        "composite (regaugeT gf gb t) w x = gb c (composite t w (gf a x)) := by"
    ],
    "M4_one_end_drops_left_law": [
        "¬ ∃ gf gb : Corner → Fin 3 → Fin 3, (∀ v x, gb v (gf v x) = x) ∧\n      ∀",
        "¬ ∃ gf gb : Corner → Fin 3 → Fin 3,\n      ∀"
    ],
    "M5_walk_composite_wrong": [
        "walkAB x = perm3 0 2 1 x := by decide",
        "walkAB x = perm3 0 1 2 x := by decide"
    ],
    "M6_moved_c_left_unchanged": [
        "triT _ _ TriLink.c x = perm3 2 0 1 x",
        "triT _ _ TriLink.c x = perm3 2 1 0 x"
    ],
    "M7_recomposite_legacy_mut": [
        "triT) walkAB x = perm3 2 0 1 x := by",
        "triT) walkAB x = perm3 2 1 1 x := by"
    ],
    "M8_change_at_c0_identity": [
        "| .c0 => perm3 1 0 2",
        "| .c0 => perm3 0 1 2"
    ],
    "M9_one_end_a_unmoved": [
        "| _, _, .a => perm3 2 1 0",
        "| _, _, .a => perm3 1 2 0"
    ],
    "M10_loop_has_fixed_point": [
        "(composite triT loopABC x) ≠ x := by decide",
        "(composite triT loopABC x) = x := by decide"
    ],
    "M11_open_walk_conjugated_at_c0": [
        "triGauge .c2 (composite triT walkAB (triGauge .c0 x))",
        "triGauge .c0 (composite triT walkAB (triGauge .c0 x))"
    ],
    "M12_left_law_countermodel_with_inverse": [
        "composite (regaugeT down up loopT) loopWord (down () 0) ≠\n        down () (composite loopT loopWord 0)",
        "composite (regaugeT up down loopT) loopWord (up () 0) ≠\n        up () (composite loopT loopWord 0)"
    ],
    "M13_right_law_countermodel_two_sided": [
        "composite (regaugeT up down loopT) (Word.nil (Hom := loopHom) ()) 0 ≠\n      up () (composite loopT (Word.nil (Hom := loopHom) ()) (down () 0))",
        "composite (regaugeT up down loopT) (Word.nil (Hom := loopHom) ()) 1 ≠\n      up () (composite loopT (Word.nil (Hom := loopHom) ()) (down () 1))"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class WalkTransportCovarianceMutationTests(unittest.TestCase):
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
            path = tmp / "WalkTransportCovarianceMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
