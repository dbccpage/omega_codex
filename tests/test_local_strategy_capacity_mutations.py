"""Statement mutations of LocalStrategyCapacity that must fail to compile.

Each mutation changes one theorem statement, one definition or one table entry so that
a statement becomes false: a threshold is lowered or raised by one, a strict bound is
made non-strict, an alphabet size is shrunk, the finite declaration is allowed to grow
with the chain length, the set of indices on which locality is asked is shrunk, the
radius at which all-index locality collapses is lowered, or one entry of a supplied
colour table is changed.

A nonzero exit code is not accepted as evidence by itself. For every mutant the test
also checks where and how the compilation fails: the first error has to lie in the
declaration named in EXPECTED_FAILURE, which is the first statement that the mutation
makes false, and it has to be of the stated kind. The two kinds are an arithmetic step
that `omega` cannot derive from the mutated bound, and a finite check that `decide`
evaluates to false. The module hands each mutated bound to such a step instead of
matching it against the original constant, so the first error is the arithmetic or the
finite check that the false statement lacks. A broken rewrite or a type mismatch
against the unmutated constant is not counted as a failure of the right kind.

Gated like the other real-Lean mutation tests. The module imports
ProfilePreorderAndGenerator, so the mutants compile with plain `lean` against the
already built library in `.lake/build/lib/lean`.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/LocalStrategyCapacity.lean"

MUTATIONS = {
    "M1_collision_non_strict": [
        "    (hbound : ∀ x, x < N → f x < M) (hlt : M < N) :\n",
        "    (hbound : ∀ x, x < N → f x < M) (hlt : M ≤ N) :\n"
    ],
    "M2_collision_iff_threshold": [
        "    (∀ f : Nat → Nat, (∀ x, x < N → f x < M) → ∃ p q, p < q ∧ q < N ∧ f p = f q) ↔\n"
        "      M < N := by\n",
        "    (∀ f : Nat → Nat, (∀ x, x < N → f x < M) → ∃ p q, p < q ∧ q < N ∧ f p = f q) ↔\n"
        "      M ≤ N := by\n"
    ],
    "M3_window_count_exponent": [
        "    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :\n"
        "    ∃ i j, i < j ∧ d < i ∧ j + d < n ∧\n",
        "    (hn : k ^ (2 * d) + 2 * d + 2 ≤ n) :\n"
        "    ∃ i j, i < j ∧ d < i ∧ j + d < n ∧\n"
    ],
    "M4_capacity_threshold_lowered": [
        "    (hloc : ViewLocal v colour d n)\n"
        "    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :\n",
        "    (hloc : ViewLocal v colour d n)\n"
        "    (hn : k ^ (2 * d + 1) + 2 * d + 1 ≤ n) :\n"
    ],
    "M5_locality_guard_shrunk": [
        "  ∃ g : List Nat → β, ∀ i, d < i → i + d < n → v i = g (colourBall colour i d)\n",
        "  ∃ g : List Nat → β, ∀ i, d < i → i + d + 1 < n → v i = g (colourBall colour i d)\n"
    ],
    "M6_radius_zero_threshold_raised": [
        "        k ^ (2 * 0 + 1) + 2 * 0 + 2 ≤ n := by\n",
        "        k ^ (2 * 0 + 1) + 2 * 0 + 3 ≤ n := by\n"
    ],
    "M7_debruijn_table_entry": [
        "  if x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 then 1 else 0\n",
        "  if x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 9 then 1 else 0\n"
    ],
    "M8_finite_declaration_grows_with_stage": [
        "  ∀ n x, x ≤ n → S.colour n x < k\n",
        "  ∀ n x, x ≤ n → S.colour n x < k + n\n"
    ],
    "M9_inherited_obstruction_threshold": [
        "    (∃ i j, BaseObstructed n i j) ↔ 3 ≤ n := by\n",
        "    (∃ i j, BaseObstructed n i j) ↔ 2 ≤ n := by\n"
    ],
    "M10_exclusion_threshold_lowered": [
        "    (∀ n, k ^ (2 * d + 1) + 2 * d + 2 ≤ n → ¬ ClearsOn S n) ∧\n",
        "    (∀ n, k ^ (2 * d + 1) + 2 * d + 1 ≤ n → ¬ ClearsOn S n) ∧\n"
    ],
    "M11_bare_clears_one_more": [
        "theorem bare_clearsOn_iff (n : Nat) : ClearsOn bare n ↔ n < 3 := by\n",
        "theorem bare_clearsOn_iff (n : Nat) : ClearsOn bare n ↔ n < 4 := by\n"
    ],
    "M12_depth_two_clears_one_more": [
        "theorem depthTwo_clearsOn_iff (n : Nat) : ClearsOn depthTwo n ↔ n ≤ 4 := by\n",
        "theorem depthTwo_clearsOn_iff (n : Nat) : ClearsOn depthTwo n ↔ n ≤ 5 := by\n"
    ],
    "M13_bare_alphabet_shrunk": [
        "    FiniteDeclaration 8 bare ∧ ¬ IdentityGrade bare ∧ ∀ n, ClearsOn bare n ↔ n < 3 := by\n",
        "    FiniteDeclaration 7 bare ∧ ¬ IdentityGrade bare ∧ ∀ n, ClearsOn bare n ↔ n < 3 := by\n"
    ],
    "M14_stagewise_alphabet_shrunk": [
        "      (∀ n x, 2 ≤ n → stagewiseFreshMark.colour n x < n - 1) ∧\n",
        "      (∀ n x, 2 ≤ n → stagewiseFreshMark.colour n x < n - 2) ∧\n"
    ],
    "M15_minimum_alphabet_off_by_one": [
        "    (∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 2 := by\n",
        "    (∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 3 := by\n"
    ],
    "M16_signature_threshold_non_strict": [
        "    (hlen : ∀ x, x < n → (sig x).length = w) (hn : 2 ^ w < n) :\n",
        "    (hlen : ∀ x, x < n → (sig x).length = w) (hn : 2 ^ w ≤ n) :\n"
    ],
    "M17_signature_exact_threshold": [
        "        ∃ p q, p < q ∧ q < n ∧ sig p = sig q) ↔ 2 ^ w < n := by\n",
        "        ∃ p q, p < q ∧ q < n ∧ sig p = sig q) ↔ 2 ^ w ≤ n := by\n"
    ],
    "M18_all_index_collapse_radius_one": [
        "    (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n)\n",
        "    (d n : Nat) (hd : 1 ≤ d) (hn : 3 ≤ n)\n"
    ],
    "M19_radius_two_word_entry": [
        "def radiusTwoColour (x : Nat) : Nat := (4980111296 / 2 ^ x) % 2\n",
        "def radiusTwoColour (x : Nat) : Nat := (4980111232 / 2 ^ x) % 2\n"
    ],
    "M20_radius_two_clears_one_more": [
        "      ∀ n, ClearsOn radiusTwoMember n ↔ n < 2 ^ (2 * 2 + 1) + 2 * 2 + 2 := by\n",
        "      ∀ n, ClearsOn radiusTwoMember n ↔ n < 2 ^ (2 * 2 + 1) + 2 * 2 + 3 := by\n"
    ]
}

# label -> (declaration in which the first error has to lie, kind of that error)
EXPECTED_FAILURE = {
    "M1_collision_non_strict": ("collision_of_lt", "omega"),
    "M2_collision_iff_threshold": ("collision_forced_iff", "omega"),
    "M3_window_count_exponent": ("colour_window_collision", "omega"),
    "M4_capacity_threshold_lowered": ("capacity_bound", "omega"),
    "M5_locality_guard_shrunk": ("local_view_blind", "omega"),
    "M6_radius_zero_threshold_raised": ("local_view_can_separate", "omega"),
    "M7_debruijn_table_entry": ("radius_one_separates_below_threshold", "decide"),
    "M8_finite_declaration_grows_with_stage": ("finite_local_not_clears", "omega"),
    "M9_inherited_obstruction_threshold": ("inherited_obstruction_iff", "omega"),
    "M10_exclusion_threshold_lowered": ("g1_class_exclusion", "omega"),
    "M11_bare_clears_one_more": ("bare_clearsOn_iff", "omega"),
    "M12_depth_two_clears_one_more": ("depthTwo_clearsOn_iff", "omega"),
    "M13_bare_alphabet_shrunk": ("bare_classification", "omega"),
    "M14_stagewise_alphabet_shrunk": ("stagewise_classification", "omega"),
    "M15_minimum_alphabet_off_by_one": ("radius_zero_minimum_alphabet", "omega"),
    "M16_signature_threshold_non_strict": ("signature_capacity", "omega"),
    "M17_signature_exact_threshold": ("signature_capacity_exact", "omega"),
    "M18_all_index_collapse_radius_one": ("all_index_locality_collapses", "omega"),
    "M19_radius_two_word_entry": ("radiusTwo_classification", "decide"),
    "M20_radius_two_clears_one_more": ("radiusTwo_classification", "omega")
}

# Patterns for the first line of the Lean message of each kind.
FAILURE_KINDS = {
    "omega": r"omega could not \w+ the goal",
    "decide": r"`decide` \w+ that the proposition"
}

ERROR_RE = re.compile(r"^.*?:(\d+):(\d+): error: (.*)$")
DECL_RE = re.compile(r"^(?:theorem|def|structure)\s+(\S+)")


def first_error(output):
    """Return (line, message) of the error with the smallest position, or None."""
    errors = []
    for line in output.splitlines():
        match = ERROR_RE.match(line)
        if match:
            errors.append((int(match.group(1)), int(match.group(2)), match.group(3)))
    if not errors:
        return None
    line, _, message = min(errors)
    return line, message


def enclosing_declaration(text, line):
    """Name of the last theorem, def or structure that starts at or before `line`."""
    name = None
    for number, content in enumerate(text.splitlines(), 1):
        if number > line:
            break
        match = DECL_RE.match(content)
        if match:
            name = match.group(1)
    return name


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LocalStrategyCapacityMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_mutation_has_an_expected_failure(self):
        self.assertEqual(set(MUTATIONS), set(EXPECTED_FAILURE))
        for label, (_, kind) in EXPECTED_FAILURE.items():
            self.assertIn(kind, FAILURE_KINDS, label)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                mutant = self.original.replace(old, new, 1)
                result = self._compile(mutant)
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                declaration, kind = EXPECTED_FAILURE[label]
                found = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(found, label + " reported no error position")
                line, message = found
                self.assertEqual(enclosing_declaration(mutant, line), declaration,
                                 label + " fails first at line %d: %s" % (line, message))
                self.assertRegex(message, FAILURE_KINDS[kind], label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "LocalStrategyCapacityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
