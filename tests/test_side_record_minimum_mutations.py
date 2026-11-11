"""Statement mutations of SideRecordMinimum that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ProfilePreorderAndGenerator, Computation.BinaryCoding and
RetentionAndRefusal; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/SideRecordMinimum.lean"

MUTATIONS = {
    "M1_side_iff_strict_bound": [
        "(∃ side, SideRecovers X C s b side) ↔ maxMult X C s ≤ 2 ^ b := by\n  constructor",
        "(∃ side, SideRecovers X C s b side) ↔ maxMult X C s < 2 ^ b := by\n  constructor"
    ],
    "M2_cube_maxMult_four": [
        "maxMult cube ones (fun l => l) = 3 := by decide",
        "maxMult cube ones (fun l => l) = 4 := by decide"
    ],
    "M3_cube_min_bits_one": [
        "minSideBits cube ones (fun l => l) = 2 := by decide",
        "minSideBits cube ones (fun l => l) = 1 := by decide"
    ],
    "M4_cube_two_bits_fail": [
        "¬ ∃ side, SideRecovers cube ones (fun l => l) 1 side := by",
        "¬ ∃ side, SideRecovers cube ones (fun l => l) 2 side := by"
    ],
    "M5_side_values_one_extra": [
        "(∀ x ∈ X, side x < 2 ^ b) ∧ ∃ d : β → Nat → Option γ",
        "(∀ x ∈ X, side x < 2 ^ b + 1) ∧ ∃ d : β → Nat → Option γ"
    ],
    "M6_code_count_reversed": [
        "(dec : ζ → γ) (hdec : ∀ x ∈ X, dec (e x) = Q x) : codeCount X Q ≤ codeCount X e := by",
        "(dec : ζ → γ) (hdec : ∀ x ∈ X, dec (e x) = Q x) : codeCount X e ≤ codeCount X Q := by"
    ],
    "M7_code_count_drops_decoder": [
        "(dec : ζ → γ) (hdec : ∀ x ∈ X, dec (e x) = Q x) : codeCount X Q ≤ codeCount X e := by",
        "(dec : ζ → γ) : codeCount X Q ≤ codeCount X e := by"
    ],
    "M8_cover_drops_nodup": [
        "theorem length_le_of_cover (L : List δ) (hnd : ND L) (N : Nat)",
        "theorem length_le_of_cover (L : List δ) (N : Nat)"
    ],
    "M9_brute_two_bits_wrong": [
        "else if (tuples 4 3).any (jointConst c q) then 2 else 3",
        "else if (tuples 4 3).any (jointConst c q) then 3 else 3"
    ],
    "M10_clog2_strict": [
        "theorem clog2_le_iff (m b : Nat) : clog2 m ≤ b ↔ m ≤ 2 ^ b := by",
        "theorem clog2_le_iff (m b : Nat) : clog2 m < b ↔ m ≤ 2 ^ b := by"
    ],
    "M11_demo_encoding_identity": [
        "def demoE (x : Nat) : Nat := if x = 2 then 1 else 0",
        "def demoE (x : Nat) : Nat := x"
    ],
    "M12_zero_bits_full_record": [
        "∃ side, SideRecovers cube ones ones 0 side :=",
        "∃ side, SideRecovers cube ones (fun l => l) 0 side :="
    ],
    "M13_below_min_drops_positive": [
        "(hpos : 0 < minSideBits X C s) :\n    ¬ ∃ side",
        ":\n    ¬ ∃ side"
    ],
    "M14_fibre_ignores_summary": [
        "| x :: X => if C x = y then s x :: fibreList C s y X else fibreList C s y X",
        "| x :: X => s x :: fibreList C s y X"
    ],
    "M15_fibre_constant_dropped": [
        "(e : α → ζ) (hfib : ∀ x1 ∈ X, ∀ x2 ∈ X, e x1 = e x2 → Q x1 = Q x2) :",
        "(e : α → ζ) :"
    ],
    "M16_bit_strings_up_to_length": [
        "(∀ x ∈ X, (side x).length = b) ∧",
        "(∀ x ∈ X, (side x).length ≤ b) ∧"
    ],
    "M17_exhaustive_count_wrong": [
        "(tuples 2 3).length * (tuples 3 3).length = 216",
        "(tuples 2 3).length * (tuples 3 3).length = 215"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SideRecordMinimumMutationTests(unittest.TestCase):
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
            path = tmp / "SideRecordMinimumMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
