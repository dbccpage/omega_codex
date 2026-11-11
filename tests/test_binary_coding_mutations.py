"""Statement mutations of BinaryCoding that must fail to compile.

Each mutation changes a definition, a theorem statement or a fixture so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. Gated like the other real-Lean mutation tests; LEAN_PATH points at the library build
(the module imports ProfilePreorderAndGenerator).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/BinaryCoding.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_width_floor_strict": [
        "      (∀ i < N, ∀ j < N, c i = c j → i = j)) ↔ N ≤ 2 ^ w :=",
        "      (∀ i < N, ∀ j < N, c i = c j → i = j)) ↔ N < 2 ^ w :="
    ],
    "M2_floor_one_less": [
        "    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) : N ≤ 2 ^ w := by",
        "    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) : N ≤ 2 ^ w - 1 := by"
    ],
    "M3_exact_width_pow_smaller_works": [
        "    (1 ≤ k → ¬ ∃ c : Nat → List Bool, (∀ i < 2 ^ k, (c i).length = k - 1) ∧",
        "    (1 ≤ k → ¬ ∃ c : Nat → List Bool, (∀ i < 2 ^ k, (c i).length = k) ∧"
    ],
    "M4_bits_roundtrip_no_mod": [
        "theorem ofBits_toBits (k n : Nat) : ofBits (toBits k n) = n % 2 ^ k := by",
        "theorem ofBits_toBits (k n : Nat) : ofBits (toBits k n) = n := by"
    ],
    "M5_ofBits_bound_off": [
        "theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by",
        "theorem ofBits_lt (l : List Bool) : ofBits l + 1 < 2 ^ l.length := by"
    ],
    "M6_encWord_length_wrong": [
        "(encWord w idx word).length = w * word.length := by",
        "(encWord w idx word).length = w + word.length := by"
    ],
    "M7_decoder_drops_width_hyp": [
        "theorem decWord_encWord (hw : 1 ≤ w) (hdec",
        "theorem decWord_encWord (hdec"
    ],
    "M8_width_zero_injective": [
        "    ¬ (∀ u v : List α, encWord 0 idx u = encWord 0 idx v → u = v) := by",
        "    (∀ u v : List α, encWord 0 idx u = encWord 0 idx v → u = v) := by"
    ],
    "M9_toBits_length_off": [
        "theorem toBits_length (k n : Nat) : (toBits k n).length = k := by",
        "theorem toBits_length (k n : Nat) : (toBits k n).length = k + 1 := by"
    ],
    "M7_decoder_width_zero_allowed": [
        "theorem decWord_encWord (hw : 1 ≤ w) (hdec",
        "theorem decWord_encWord (hw : 0 ≤ w) (hdec"
    ],
    "M10_marks_relabel_not_injective": [
        "    {u v : List α} (h : (encWord w idx u).map e = (encWord w idx v).map e) : u = v := by",
        "    {u v : List α} (h : (encWord w idx u).map e = (encWord w idx v).map e) : u ≠ v := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class BinaryCodingMutationTests(unittest.TestCase):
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
            path = tmp / "BinaryCodingMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
