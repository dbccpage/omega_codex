"""Statement mutations of ModularRecoupling that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WeylHeisenbergWigner; each copy is compiled with `lake env lean`, so
the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample; all refutations are appended to the unmutated module and must
  compile with no `sorry`. This shows the mutated statement is false, independently of
  why the mutated proof script stops.

To keep the run short, a mutant is compiled on a copy of the module cut after the
section that contains the mutation (the sections are marked `/-! ## n.`); later sections
only use earlier ones.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ModularRecoupling.lean"
END = "end WitnessedDifference.ModularRecoupling"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_hypercharge_down_quark": (
        "theorem sm_su3 : su3Trace 1 4 (-2) = 0 := by decide",
        "theorem sm_su3 : su3Trace 1 4 (-1) = 0 := by decide",
        "sm_su3", "decide"),
    "M2_cubic_dossier_coefficient": (
        "cubeTrace n m 1 4 (-2) (-3) (-6) = 54 * (3 * m - n) := by\n  simp only",
        "cubeTrace n m 1 4 (-2) (-3) (-6) = 162 * (3 * m - n) := by\n  simp only",
        "sm_cube", "refute"),
    "M3_su2_trace_sign": (
        "theorem sm_su2 (n m : Int) : su2Trace n m 1 (-3) = n - 3 * m := by",
        "theorem sm_su2 (n m : Int) : su2Trace n m 1 (-3) = n + 3 * m := by",
        "sm_su2", "refute"),
    "M4_cube_vanishes_at_two": (
        "theorem sm_cube_vanish_iff (n m : Int) : cubeTrace n m 1 4 (-2) (-3) (-6) = 0 ↔ n = 3 * m := by",
        "theorem sm_cube_vanish_iff (n m : Int) : cubeTrace n m 1 4 (-2) (-3) (-6) = 0 ↔ n = 2 * m := by",
        "sm_cube_vanish_iff", "refute"),
    "M5_reduction_drops_b_nonzero": (
        "theorem cube_reduction_vanish_iff (N b c : Int) (hN : N ≠ 0) (hb : b ≠ 0) :",
        "theorem cube_reduction_vanish_iff (N b c : Int) (hN : N ≠ 0) :",
        "cube_reduction_vanish_iff", "refute"),
    "M6_reduction_drops_n_nonzero": (
        "theorem cube_reduction_vanish_iff (N b c : Int) (hN : N ≠ 0) (hb : b ≠ 0) :",
        "theorem cube_reduction_vanish_iff (N b c : Int) (hb : b ≠ 0) :",
        "cube_reduction_vanish_iff", "refute"),
    "M7_reduction_coefficient": (
        "      6 * (N * b * (N * b * (N * b) - c * c)) := by\n  have h",
        "      4 * (N * b * (N * b * (N * b) - c * c)) := by\n  have h",
        "cube_reduction", "refute"),
    "M8_q8_commuting_pairs": (
        "theorem q8_commuting_pairs : pairCount 8 (fun a b => q8mul a b == q8mul b a) = 40 := by decide",
        "theorem q8_commuting_pairs : pairCount 8 (fun a b => q8mul a b == q8mul b a) = 48 := by decide",
        "q8_commuting_pairs", "decide"),
    "M9_q8_table_orientation": (
        "  | 1, 2 => (false, 3)",
        "  | 1, 2 => (true, 3)",
        "q8_laws", "decide"),
    "M10_s3_class_count": (
        "theorem s3_classes : (classLeaders 6 s3mul s3inv).length = 3 ∧",
        "theorem s3_classes : (classLeaders 6 s3mul s3inv).length = 2 ∧",
        "s3_classes", "decide"),
    "M11_commutator_minus_one_count": (
        "pairCount 8 (fun a b => comm8 a b == 1) = 24 ∧",
        "pairCount 8 (fun a b => comm8 a b == 1) = 16 ∧",
        "q8_commutator_census", "decide"),
    "M12_q8_genus_two": (
        "theorem q8_genus_two : genusTwo 8 q8mul comm8 0 = 2176 ∧",
        "theorem q8_genus_two : genusTwo 8 q8mul comm8 0 = 2304 ∧",
        "q8_genus_two", "refute"),
    "M13_loop_associative": (
        "(∀ a c, ∃ b, loop5 a b = c) ∧ ¬ (∀ a b c,",
        "(∀ a c, ∃ b, loop5 a b = c) ∧ (∀ a b c,",
        "latin_loop_not_group", "decide"),
    "M14_q8_degrees_abelian": (
        "theorem q8_degrees : ([1, 1, 1, 1, 2].map fun d => d * d).sum = 8 ∧\n    [1, 1, 1, 1, 2].length",
        "theorem q8_degrees : ([1, 1, 1, 1, 1, 1, 1, 1].map fun d => d * d).sum = 8 ∧\n    [1, 1, 1, 1, 1, 1, 1, 1].length",
        "q8_degrees", "decide"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M2_cubic_dossier_coefficient": """
example (H : ∀ n m : Int, cubeTrace n m 1 4 (-2) (-3) (-6) = 162 * (3 * m - n)) : False := by
  have h := H 0 1
  rw [sm_cube] at h
  omega
""",
    "M3_su2_trace_sign": """
example (H : ∀ n m : Int, su2Trace n m 1 (-3) = n + 3 * m) : False := by
  have h := H 0 1
  rw [sm_su2] at h
  omega
""",
    "M4_cube_vanishes_at_two": """
example (H : ∀ n m : Int, cubeTrace n m 1 4 (-2) (-3) (-6) = 0 ↔ n = 2 * m) : False := by
  have h := (H 2 1).2 rfl
  rw [sm_cube] at h
  omega
""",
    "M5_reduction_drops_b_nonzero": """
example (H : ∀ N b c : Int, N ≠ 0 →
    (cubeTrace N 1 b (b + c) (b - c) (-(N * b)) (-(N * b) - N * b) = 0 ↔ N * b * (N * b) = c * c)) :
    False := absurd ((H 1 0 1 (by decide)).1 (by decide)) (by decide)
""",
    "M6_reduction_drops_n_nonzero": """
example (H : ∀ N b c : Int, b ≠ 0 →
    (cubeTrace N 1 b (b + c) (b - c) (-(N * b)) (-(N * b) - N * b) = 0 ↔ N * b * (N * b) = c * c)) :
    False := absurd ((H 0 1 1 (by decide)).1 (by decide)) (by decide)
""",
    "M7_reduction_coefficient": """
example (H : ∀ N b c : Int, cubeTrace N 1 b (b + c) (b - c) (-(N * b)) (-(N * b) - N * b) =
    4 * (N * b * (N * b * (N * b) - c * c))) : False := absurd (H 1 1 0) (by decide)
""",
    "M12_q8_genus_two": """
example (H : genusTwo 8 q8mul comm8 0 = 2304 ∧
    4 * genusTwo 8 q8mul comm8 0 = mednykhCleared 8 [1, 1, 1, 1, 2]) : False :=
  absurd (H.1.symm.trans q8_genus_two.1) (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
SECTION = "\n/-! ## "


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


def cut_after_section(text, position):
    """The module up to the section header that follows `position`, closed again."""
    nxt = text.find(SECTION, position)
    if nxt < 0:
        return text
    return text[:nxt] + "\n\n" + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ModularRecouplingMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        self.assertEqual(self.original.count(END), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(END, block + "\n" + END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {}
        for label, (old, new, _decl, _kind) in MUTATIONS.items():
            pos = self.original.index(old)
            mutated = self.original.replace(old, new, 1)
            texts[label] = cut_after_section(mutated, pos)
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide`", line, label)
                    self.assertIn("that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "ModularRecouplingMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
