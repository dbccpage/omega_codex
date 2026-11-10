"""Statement mutations of ContextParityCertificates that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ContextParityCertificates.lean"

MUTATIONS = {
    "M1_soundness_drops_odd_count": [
        "theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs)\n    (ho : cs.length % 2 = 1) :\n",
        "theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs) :\n"
    ],
    "M2_soundness_drops_even_degrees": [
        "theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs)\n    (ho : cs.length % 2 = 1) :\n",
        "theorem parity_certificate_sound (cs : List (List Nat))\n    (ho : cs.length % 2 = 1) :\n"
    ],
    "M3_total_even_becomes_odd": [
        "    total v cs % 2 = 0 := by\n  rw [sum_flatten]",
        "    total v cs % 2 = 1 := by\n  rw [sum_flatten]"
    ],
    "M4_odd_size_drops_odd_d": [
        "theorem no_odd_size_certificate (cs : List (List Nat)) (d : Nat) (hd : d % 2 = 1)\n    (hu : ∀ c ∈ cs, c.length = d) :\n",
        "theorem no_odd_size_certificate (cs : List (List Nat)) (d : Nat)\n    (hu : ∀ c ∈ cs, c.length = d) :\n"
    ],
    "M5_double_count_drops_nodup": [
        "    (hR : R.Nodup) (hcov : ∀ x ∈ cs.flatten, x ∈ R) :\n",
        "    (hcov : ∀ x ∈ cs.flatten, x ∈ R) :\n"
    ],
    "M6_cycle_fixture_valuation": [
        "def altVal (n : Nat) : Nat := if n % 2 = 0 then 1 else 0",
        "def altVal (n : Nat) : Nat := if n % 3 = 0 then 1 else 0"
    ],
    "M7_mermin_peres_third_column_even": [
        "(s1 ^^ s4 ^^ s7) = false ∧ (s2 ^^ s5 ^^ s8) = true) := by\n  decide",
        "(s1 ^^ s4 ^^ s7) = false ∧ (s2 ^^ s5 ^^ s8) = false) := by\n  decide"
    ],
    "M8_ghz_first_product_flipped": [
        "      ¬ (sgn x1 * sgn x2 * sgn x3 = 1 ∧",
        "      ¬ (sgn x1 * sgn x2 * sgn x3 = -1 ∧"
    ],
    "M9_sign_convention_collapsed": [
        "def sgn (b : Bool) : Int := if b then -1 else 1",
        "def sgn (b : Bool) : Int := if b then 1 else 1"
    ],
    "M10_specker_drops_third_pair": [
        "    (hbc : MargBC d000 d001 d010 d011 d100 d101 d110 d111)\n    (hca : MargCA d000 d001 d010 d011 d100 d101 d110 d111) : False := by\n  unfold MargAB at hab\n  unfold MargBC at hbc\n  unfold MargCA at hca\n",
        "    (hbc : MargBC d000 d001 d010 d011 d100 d101 d110 d111) : False := by\n  unfold MargAB at hab\n  unfold MargBC at hbc\n"
    ],
    "M11_specker_drops_nonnegativity": [
        "    (n0 : 0 ≤ d000) (n7 : 0 ≤ d111)\n",
        "    (n0 : 0 ≤ d000)\n"
    ],
    "M12_specker_fixture_mass_changed": [
        "abbrev MargAB (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=\n  d000 + d001 = 0 ∧ d010 + d011 = 1 ∧ d100 + d101 = 1 ∧ d110 + d111 = 0",
        "abbrev MargAB (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=\n  d000 + d001 = 0 ∧ d010 + d011 = 2 ∧ d100 + d101 = 1 ∧ d110 + d111 = 0"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ContextParityCertificatesMutationTests(unittest.TestCase):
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
            path = tmp / "ContextParityCertificatesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
