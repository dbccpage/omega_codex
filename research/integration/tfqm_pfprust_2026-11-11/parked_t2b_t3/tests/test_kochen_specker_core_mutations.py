"""Statement mutations of KochenSpeckerCore that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so that
the statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests. The module imports
nothing; each copy is compiled with `lake env lean`, so it need not be a build root.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`; all
  refutations are appended to the unmutated module and must compile with no `sorry`.
To keep the test fast, a mutant whose target declaration comes before `core_unsat` is
compiled on a copy cut after that declaration.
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
SOURCE = ROOT / "lean4/WitnessedDifference/KochenSpeckerCore.lean"
END = "end WitnessedDifference.KochenSpeckerCore"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_core_ray_moved": (
        "def r0 : V3 := ⟨0, 0, 1⟩",
        "def r0 : V3 := ⟨0, 1, 1⟩",
        "core_frames_are_frames", "decide"),
    "M2_dot_sign_flipped": (
        "def dot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z",
        "def dot (u v : V3) : Int := u.x * v.x + u.y * v.y - u.z * v.z",
        "box_orthogonal_pairs", "decide"),
    "M3_box_ray_count": (
        "theorem boxRays_length : boxRays.length = 49 := by decide",
        "theorem boxRays_length : boxRays.length = 48 := by decide",
        "boxRays_length", "decide"),
    "M4_box_pair_count": (
        "theorem box_orthogonal_pairs : pairCount boxRays = 138 := by decide",
        "theorem box_orthogonal_pairs : pairCount boxRays = 139 := by decide",
        "box_orthogonal_pairs", "decide"),
    "M5_core_all_in_box": (
        "coreFrames.all (fun t => 2 ≤ t.boxCount) = true := by decide",
        "coreFrames.all (fun t => 3 ≤ t.boxCount) = true := by decide",
        "core_frames_meet_box", "decide"),
    "M6_core_minus_first_frame": (
        "theorem core_unsat (c : V3 → Nat) : ¬ Sat c coreFrames := by",
        "theorem core_unsat (c : V3 → Nat) : ¬ Sat c (coreFrames.eraseIdx 0) := by",
        "core_unsat", "refute"),
    "M7_frame_function_hypothesis_dropped": (
        "theorem no_nat_frame_function (f : V3 → Nat) (hF : IsFrameFunction f) : False :=",
        "theorem no_nat_frame_function (f : V3 → Nat) : False :=",
        "no_nat_frame_function", "refute"),
    "M8_minimality_witness_entry": (
        "  [[r3, r4, r5, r7, r8, r11, r12, r24, r25, r27, r28, r46, r47, r48, r49, r50, r51, r52],",
        "  [[r4, r5, r7, r8, r11, r12, r24, r25, r27, r28, r46, r47, r48, r49, r50, r51, r52],",
        "core_deletion_minimal", "decide"),
    "M9_box_triple_count": (
        "boxTriples.length = 26 ∧ tripleCount boxRays = 26 := by",
        "boxTriples.length = 26 ∧ tripleCount boxRays = 25 := by",
        "box_triples_complete", "decide"),
    "M10_box_triples_not_colourable": (
        "theorem box_triples_colourable : satB (indicator boxTriplesOnes) boxTriples = true := by decide",
        "theorem box_triples_colourable : satB (indicator boxTriplesOnes) boxTriples = false := by decide",
        "box_triples_colourable", "decide"),
    "M11_frame_function_relaxed_to_le": (
        "  ∀ u v w : V3, IsFrame u v w → f u + f v + f w = 1",
        "  ∀ u v w : V3, IsFrame u v w → f u + f v + f w ≤ 1",
        "sat_of_frames", "refute"),
    "M12_core_minus_frame_20": (
        "theorem core_unsat (c : V3 → Nat) : ¬ Sat c coreFrames := by",
        "theorem core_unsat (c : V3 → Nat) : ¬ Sat c (coreFrames.eraseIdx 20) := by",
        "core_unsat", "refute"),
    "M13_completion_not_normalised": (
        "    (inBox a && inBox b && !inBox c && c == primNorm (cross a b))",
        "    (inBox a && inBox b && !inBox c && c == cross a b)",
        "core_frames_from_box", "decide"),
}

REFUTATIONS = {
    "M6_core_minus_first_frame": """
example (H : ∀ c : V3 → Nat, ¬ Sat c (coreFrames.eraseIdx 0)) : False :=
  H _ (sat_of_satB _ _ (core_deletion_minimal 0))
""",
    "M7_frame_function_hypothesis_dropped": """
example (H : ∀ f : V3 → Nat, False) : False := H (fun _ => 0)
""",
    # the relaxed class makes both sat_of_frames and no_nat_frame_function false: f = 0
    "M11_frame_function_relaxed_to_le": """
example (H : ∀ f : V3 → Nat, (∀ u v w : V3, IsFrame u v w → f u + f v + f w ≤ 1) → False) :
    False := H (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _)
""",
    "M12_core_minus_frame_20": """
example (H : ∀ c : V3 → Nat, ¬ Sat c (coreFrames.eraseIdx 20)) : False :=
  H _ (sat_of_satB _ _ (core_deletion_minimal 20))
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
CUT_BEFORE = "theorem core_unsat"


def declaration_at(text, line_no):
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


def cut_after(text, decl):
    """Keep the module up to the end of declaration `decl` when it precedes core_unsat."""
    lines = text.splitlines()
    start = next(i for i, l in enumerate(lines)
                 if (m := DECL_START.match(l)) and m.group(1) == decl)
    if start > next(i for i, l in enumerate(lines) if l.startswith(CUT_BEFORE)):
        return text
    end = next((j for j in range(start + 1, len(lines))
                if DECL_START.match(lines[j]) or lines[j].startswith("/-")), len(lines))
    return "\n".join(lines[:end]) + "\n\n" + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class KochenSpeckerCoreMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_original_with_refutations_compiles(self):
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
        texts = {label: cut_after(self.original.replace(old, new, 1), decl)
                 for label, (old, new, decl, _kind) in MUTATIONS.items()}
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
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "KochenSpeckerCoreMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
