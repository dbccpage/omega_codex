"""Statement mutations of SeparatedWordsStateBound that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports BehavioralQuotient and ObserverResolution; LEAN_PATH points at the
library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/SeparatedWordsStateBound.lean"

MUTATIONS = {
    "M1_state_bound_strict": [
        "(hM : Recognizes M L) (w : Fin k → List α) (hsep : PairwiseSeparated L w) : k ≤ m :=\n",
        "(hM : Recognizes M L) (w : Fin k → List α) (hsep : PairwiseSeparated L w) : k + 1 ≤ m :=\n"
    ],
    "M2_state_bound_drops_recognition": [
        "(hM : Recognizes M L) (w : Fin k → List α) (hsep : PairwiseSeparated L w) : k ≤ m :=\n",
        "(w : Fin k → List α) (hsep : PairwiseSeparated L w) : k ≤ m :=\n"
    ],
    "M3_code_bound_drops_injectivity": [
        "(hcode : ∀ s t, code s = code t → s = t) {L",
        "{L"
    ],
    "M4_abb_minimum_five": [
        "theorem abb_minimum : StateMinimum Labb 4",
        "theorem abb_minimum : StateMinimum Labb 5"
    ],
    "M5_third_minimum_seven": [
        "theorem third_minimum : StateMinimum L3 8",
        "theorem third_minimum : StateMinimum L3 7"
    ],
    "M6_abb_no_four_state": [
        "theorem abb_no_three_state : ¬ ∃ M : DFA (Fin 3) Sym",
        "theorem abb_no_three_state : ¬ ∃ M : DFA (Fin 4) Sym"
    ],
    "M7_third_no_eight_state": [
        "theorem third_no_seven_state : ¬ ∃ M : DFA (Fin 7) Sym",
        "theorem third_no_seven_state : ¬ ∃ M : DFA (Fin 8) Sym"
    ],
    "M8_abb_table_entry_redirected": [
        "    | b, 2 => 3\n",
        "    | b, 2 => 0\n"
    ],
    "M9_abb_separator_too_short": [
        "  | 0, 1 => [b, b]\n",
        "  | 0, 1 => [b]\n"
    ],
    "M10_abb_access_word_wrong": [
        "  | 2 => [a, b]\n  | _ => [a, b, b]",
        "  | 2 => [b, b]\n  | _ => [a, b, b]"
    ],
    "M11_abb_language_ends_ab": [
        "def Labb (w : List Sym) : Prop := ∃ u, w = u ++ [a, b, b]",
        "def Labb (w : List Sym) : Prop := ∃ u, w = u ++ [a, b]"
    ],
    "M12_third_accept_second_bit": [
        "accept := fun s => decide (4 ≤ s.val)",
        "accept := fun s => decide (2 ≤ s.val)"
    ],
    "M13_third_language_second_from_end": [
        "def L3 (w : List Sym) : Prop := ∃ u x y, w = u ++ [a, x, y]",
        "def L3 (w : List Sym) : Prop := ∃ u x y, w = u ++ [x, a, y]"
    ],
    "M14_third_access_word_wrong": [
        "  | 5 => [a, b, a]\n",
        "  | 5 => [a, a, b]\n"
    ],
    "M15_third_separators_drop_bb": [
        "∃ z, z ∈ [[], [b], [b, b]] ∧",
        "∃ z, z ∈ [[], [b]] ∧"
    ],
    "M16_a_same_state_as_empty": [
        "Labb ([] ++ z) ↔ Labb ([b] ++ z)",
        "Labb ([] ++ z) ↔ Labb ([a] ++ z)"
    ],
    "M17_no_smaller_drops_strictness": [
        "(hsep : PairwiseSeparated L w) (hlt : m < k) :",
        "(hsep : PairwiseSeparated L w) (hlt : m ≤ k) :"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SeparatedWordsStateBoundMutationTests(unittest.TestCase):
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
            path = tmp / "SeparatedWordsStateBoundMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
