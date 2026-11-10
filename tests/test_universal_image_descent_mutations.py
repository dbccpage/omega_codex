"""Statement mutations of UniversalImageDescent that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WitnessedDifference.Descent, so LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/UniversalImageDescent.lean"

MUTATIONS = {
    "M1_allAlong_negated_body": [
        "def allAlong {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=\n  ∀ x, q x = y → A x\n",
        "def allAlong {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=\n  ∀ x, q x = y → ¬ A x\n"
    ],
    "M2_adjunction_reversed_left": [
        "    (∀ x, B (q x) → A x) ↔ (∀ y, B y → allAlong q A y) :=\n  ⟨fun h y",
        "    (∀ x, A x → B (q x)) ↔ (∀ y, B y → allAlong q A y) :=\n  ⟨fun h y"
    ],
    "M3_sound_converse": [
        "    (A : X → Prop) (x : X) : allAlong q A (q x) → A x :=\n",
        "    (A : X → Prop) (x : X) : A x → allAlong q A (q x) :=\n"
    ],
    "M4_greatest_reversed": [
        "∀ B : Y → Prop, (∀ x, B (q x) → A x) → ∀ y, B y → allAlong q A y :=\n  ⟨allAlong_sound",
        "∀ B : Y → Prop, (∀ x, B (q x) → A x) → ∀ y, allAlong q A y → B y :=\n  ⟨allAlong_sound"
    ],
    "M5_fiber_constant_conjunction": [
        "  ∀ x x', q x = q x' → (A x ↔ A x')\n",
        "  ∀ x x', q x = q x' → (A x ∧ A x')\n"
    ],
    "M6_and_becomes_or": [
        "allAlong q (fun x => A x ∧ B x) y ↔ allAlong q A y ∧ allAlong q B y :=",
        "allAlong q (fun x => A x ∧ B x) y ↔ allAlong q A y ∨ allAlong q B y :="
    ],
    "M7_off_image_drops_hypothesis": [
        "    (A : X → Prop) (y : Y) (hy : ∀ x, q x ≠ y) : allAlong q A y :=",
        "    (A : X → Prop) (y : Y) : allAlong q A y :="
    ],
    "M8_one_point_map_hits_false": [
        "def onePoint : Unit → Bool := fun _ => true",
        "def onePoint : Unit → Bool := fun _ => false"
    ],
    "M9_offimage_fixture_wrong_report": [
        "allAlong onePoint (fun _ => False) false ∧\n      ¬ allAlong onePoint (fun _ => False) true",
        "allAlong onePoint (fun _ => False) true ∧\n      ¬ allAlong onePoint (fun _ => False) false"
    ],
    "M10_disjunction_fixture_both_true": [
        "allAlong collapse (fun x => x = true ∨ x = false) () ∧",
        "allAlong collapse (fun x => x = true ∨ x = true) () ∧"
    ],
    "M11_mixed_fiber_pointwise_a_false": [
        "      (fun x : Bool => x = true) true :=",
        "      (fun x : Bool => x = true) false :="
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class UniversalImageDescentMutationTests(unittest.TestCase):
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
            path = tmp / "UniversalImageDescentMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
