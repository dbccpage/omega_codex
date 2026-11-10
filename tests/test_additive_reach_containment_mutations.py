"""Statement mutations of AdditiveReachContainment that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false. A mutation that still compiles means the
module did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports InternalMetatheory, so the mutants compile
with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/AdditiveReachContainment.lean"

MUTATIONS = {
    "M01_step_size_plus_two": [
        "theorem step_size {N : Nat} {s t : St} (h : Step N s t) : size N t = size N s + 1 := by",
        "theorem step_size {N : Nat} {s t : St} (h : Step N s t) : size N t = size N s + 2 := by"
    ],
    "M02_step4_size_plus_two": [
        "theorem step4_size {N : Nat} {s t : MSt} (h : Step4 N s t) : size4 N t = size4 N s + 1 := by",
        "theorem step4_size {N : Nat} {s t : MSt} (h : Step4 N s t) : size4 N t = size4 N s + 2 := by"
    ],
    "M03_step_adds_present_term": [
        "(ht : t < N) (hn : s.T t = false) : Step N s (s.addTerm t)",
        "(ht : t < N) (hn : s.T t = true) : Step N s (s.addTerm t)"
    ],
    "M04_step_adds_present_assertion": [
        "(hyt : s.T y = true) (hxy : x ≠ y) (hn : s.A x y = false) :",
        "(hyt : s.T y = true) (hxy : x ≠ y) (hn : s.A x y = true) :"
    ],
    "M05_contains_forgets_second_name": [
        "    s.a = g.a ∧ s.b = g.b\n\n/-- No assertion of a term to itself. -/",
        "    s.a = g.a\n\n/-- No assertion of a term to itself. -/"
    ],
    "M06_iff_contains_drops_legal": [
        "theorem reach_iff_contains {N : Nat} {s g : St} (hl : Legal g) (hw : Wf N g) :",
        "theorem reach_iff_contains {N : Nat} {s g : St} (hw : Wf N g) :"
    ],
    "M07_wf_drops_second_endpoint": [
        "def Wf (N : Nat) (g : St) : Prop :=\n  (∀ i, g.T i = true → i < N) ∧ (∀ x y, g.A x y = true → g.T x = true ∧ g.T y = true)",
        "def Wf (N : Nat) (g : St) : Prop :=\n  (∀ i, g.T i = true → i < N) ∧ (∀ x y, g.A x y = true → g.T x = true)"
    ],
    "M08_exact_length_off_by_one": [
        "∃ n, Reach N s g n ∧ n + size N s = size N g ∧ ∀ m, Reach N s g m → m = n := by",
        "∃ n, Reach N s g n ∧ n + size N s + 1 = size N g ∧ ∀ m, Reach N s g m → m = n := by"
    ],
    "M09_antisymm_one_step": [
        "    (h2 : Reach N t s m) : n = 0 ∧ m = 0 ∧ s = t :=",
        "    (h2 : Reach N t s m) : n = 1 ∧ m = 0 ∧ s = t :="
    ],
    "M10_no_return_allows_empty": [
        "theorem reach_no_return {N : Nat} {s t : St} {n m : Nat} (h1 : Reach N s t n) (hn : 0 < n)",
        "theorem reach_no_return {N : Nat} {s t : St} {n m : Nat} (h1 : Reach N s t n) (hn : 0 ≤ n)"
    ],
    "M11_length_unique_off_by_one": [
        "    (h2 : Reach N s t m) : n = m :=",
        "    (h2 : Reach N s t m) : n = m + 1 :="
    ],
    "M12_contains4_multiplicity_reversed": [
        "(∀ x y, s.M x y ≤ g.M x y) ∧ s.a = g.a",
        "(∀ x y, g.M x y ≤ s.M x y) ∧ s.a = g.a"
    ],
    "M13_iff_contains4_drops_legal": [
        "theorem reach4_iff_contains {N : Nat} {s g : MSt} (hl : Legal4 g) (hw : Wf4 N g) :",
        "theorem reach4_iff_contains {N : Nat} {s g : MSt} (hw : Wf4 N g) :"
    ],
    "M14_mult_le_reversed": [
        "    s.M x y ≤ t.M x y :=\n  (reach4_contains h).2.1 x y",
        "    t.M x y ≤ s.M x y :=\n  (reach4_contains h).2.1 x y"
    ],
    "M15_comparison_drops_target_simple": [
        "theorem reach4_iff_reach {N : Nat} {s t : MSt} (hs : Simple s) (ht : Simple t)\n",
        "theorem reach4_iff_reach {N : Nat} {s t : MSt} (hs : Simple s)\n"
    ],
    "M16_simple_allows_two": [
        "def Simple (s : MSt) : Prop := ∀ x y, s.M x y ≤ 1",
        "def Simple (s : MSt) : Prop := ∀ x y, s.M x y ≤ 2"
    ],
    "M17_support_threshold_two": [
        "def supp (s : MSt) : St := ⟨s.T, fun x y => decide (0 < s.M x y), s.a, s.b⟩",
        "def supp (s : MSt) : St := ⟨s.T, fun x y => decide (1 < s.M x y), s.a, s.b⟩"
    ],
    "M18_third_example_wrong_length": [
        "theorem third_example : Reach 3 s0 g0 2 ∧",
        "theorem third_example : Reach 3 s0 g0 1 ∧"
    ],
    "M19_counted_example_wrong_size": [
        "size4 3 m0 = 2 ∧ size4 3 m1 = 4 := by\n  have hs",
        "size4 3 m0 = 2 ∧ size4 3 m1 = 3 := by\n  have hs"
    ],
    "M20_restricted_jump_by_one": [
        "restrictedSize 2 (s.addTerm 1) = restrictedSize 2 s + 2 := by",
        "restrictedSize 2 (s.addTerm 1) = restrictedSize 2 s + 1 := by"
    ],
    "M21_loop_fixture_is_legal": [
        "    Contains s0 gLoop ∧ Wf 3 gLoop ∧ ¬ Legal gLoop ∧",
        "    Contains s0 gLoop ∧ Wf 3 gLoop ∧ Legal gLoop ∧"
    ],
    "M22_dangling_fixture_is_closed": [
        "    Contains s0 gDangling ∧ Legal gDangling ∧ ¬ Closed gDangling ∧",
        "    Contains s0 gDangling ∧ Legal gDangling ∧ Closed gDangling ∧"
    ],
    "M23_counted_loop_multiplicity_zero": [
        "fun x y => if x = 0 ∧ y = 0 then 1 else 0, 0, 1⟩",
        "fun x y => if x = 0 ∧ y = 0 then 0 else 0, 0, 1⟩"
    ],
    "X01_reach_size_plus1": [
        "    size N t = size N s + n :=\n  chain_measure (size N)",
        "    size N t = size N s + n + 1 :=\n  chain_measure (size N)"
    ],
    "X02_iff_contains_size_off": [
        "(hw : Wf N g) :\n    Reach N s g n ↔ Contains s g ∧ size N g = size N s + n",
        "(hw : Wf N g) :\n    Reach N s g n ↔ Contains s g ∧ size N g = size N s + n + 1"
    ],
    "X03_reach4_size": [
        "    size4 N t = size4 N s + n :=\n  chain_measure",
        "    size4 N t = size4 N s + n + 1 :=\n  chain_measure"
    ],
    "X04_reach4_length_unique": [
        "    (h2 : Reach4 N s t m) : n = m :=",
        "    (h2 : Reach4 N s t m) : n = m + 1 :="
    ],
    "X05_reach4_antisymm": [
        "    (h2 : Reach4 N t s m) : n = 0 ∧ m = 0 ∧ s = t :=",
        "    (h2 : Reach4 N t s m) : n = 1 ∧ m = 0 ∧ s = t :="
    ],
    "X06_reach4_no_return": [
        "theorem reach4_no_return {N : Nat} {s t : MSt} {n m : Nat} (h1 : Reach4 N s t n)\n    (hn : 0 < n)",
        "theorem reach4_no_return {N : Nat} {s t : MSt} {n m : Nat} (h1 : Reach4 N s t n)\n    (hn : 0 ≤ n)"
    ],
    "X07_exact_length4": [
        "∃ n, Reach4 N s g n ∧ n + size4 N s = size4 N g ∧ ∀ m,",
        "∃ n, Reach4 N s g n ∧ n + size4 N s + 1 = size4 N g ∧ ∀ m,"
    ],
    "X08_reach4_iff_contains_size": [
        "Reach4 N s g n ↔ Contains4 s g ∧ size4 N g = size4 N s + n",
        "Reach4 N s g n ↔ Contains4 s g ∧ size4 N g = size4 N s + n + 1"
    ],
    "X09_source_fixture_is_simple": [
        "fun x y => if x = 0 ∧ y = 1 then 2 else 0, 0, 1⟩\n\ndef tt",
        "fun x y => if x = 0 ∧ y = 1 then 1 else 0, 0, 1⟩\n\ndef tt"
    ],
    "X10_big_term_inside_bound": [
        "fun i => decide (i = 0 ∨ i = 5), fun _ _ => false",
        "fun i => decide (i = 0 ∨ i = 2), fun _ _ => false"
    ],
    "X11_one_step_claim_zero": [
        "¬ Simple m1 ∧ Reach 3 (supp m0) (supp m1) 1 ∧",
        "¬ Simple m1 ∧ Reach 3 (supp m0) (supp m1) 0 ∧"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AdditiveReachContainmentMutationTests(unittest.TestCase):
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
            path = tmp / "AdditiveReachContainmentMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
