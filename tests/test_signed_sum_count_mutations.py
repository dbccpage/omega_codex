"""Statement mutations of SignedSumCount that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports only Lean core; LEAN_PATH is set to the library build for uniformity.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/SignedSumCount.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_width_drops_plus_one": [
        "    ∀ c ∈ cnf n p, c.length ≤ max (degree p + 1) 3 := by",
        "    ∀ c ∈ cnf n p, c.length ≤ max (degree p) 3 := by"
    ],
    "M2_width_four_to_three": [
        "    ∀ c ∈ cnf n p, c.length ≤ 4 := by",
        "    ∀ c ∈ cnf n p, c.length ≤ 3 := by"
    ],
    "M3_clause_bound_eight_m_minus_two": [
        "    (cnf n p).length ≤ 8 * p.length - 1 ∧ (cnf n p).length ≤ 8 * p.length + 1 := by",
        "    (cnf n p).length ≤ 8 * p.length - 2 ∧ (cnf n p).length ≤ 8 * p.length + 1 := by"
    ],
    "M4_exact_count_xor_off_by_one": [
        "      (if p.length = 0 then 0 else 4 * p.length - 1) := by",
        "      (if p.length = 0 then 0 else 4 * p.length - 2) := by"
    ],
    "M5_parsimony_wrong_value": [
        "      ys = forcedY x p ∧ zs = forcedZ x p ∧ eval x p = false := by",
        "      ys = forcedY x p ∧ zs = forcedZ x p ∧ eval x p = true := by"
    ],
    "M6_models_off_by_one": [
        "    models n p = zeros n p := by",
        "    models n p = zeros n p + 1 := by"
    ],
    "M7_signed_sum_wrong_power": [
        "    signedSum n p = 2 * (models n p : Int) - 2 ^ n := by",
        "    signedSum n p = 2 * (models n p : Int) - 2 ^ (n + 1) := by"
    ],
    "M8_xor_clause_sign_flipped": [
        "     [(n + m + j, true), (n + m + j - 1, true), (n + j, false)]]",
        "     [(n + m + j, true), (n + m + j - 1, true), (n + j, true)]]"
    ],
    "M9_unit_clause_positive": [
        "def unitClause (n m : Nat) : CNF := if m = 0 then [] else [[(n + m + m - 1, false)]]",
        "def unitClause (n m : Nat) : CNF := if m = 0 then [] else [[(n + m + m - 1, true)]]"
    ],
    "M10_vars_bound_minus_one": [
        "    ∀ c ∈ cnf n p, ∀ l ∈ c, l.1 < numVars n p := by",
        "    ∀ c ∈ cnf n p, ∀ l ∈ c, l.1 < numVars n p - 1 := by"
    ],
    "M11_fixture_signed_sum": [
        "models 3 [[0, 1, 2]] = 7 ∧ zeros 3 [[0, 1, 2]] = 7 ∧ signedSum 3 [[0, 1, 2]] = 6 := by",
        "models 3 [[0, 1, 2]] = 7 ∧ zeros 3 [[0, 1, 2]] = 7 ∧ signedSum 3 [[0, 1, 2]] = 4 := by"
    ],
    "M12_countermodel_wellformed_equal": [
        "    ¬ WellFormed 1 [[0], [1]] ∧ models 1 [[0], [1]] = 2 ∧ zeros 1 [[0], [1]] = 1 := by decide",
        "    ¬ WellFormed 1 [[0], [1]] ∧ models 1 [[0], [1]] = 1 ∧ zeros 1 [[0], [1]] = 1 := by decide"
    ],
    "M13_monomial_clause_polarity": [
        "  mono.map (fun i => [(yv, false), (i, true)]) ++ [(yv, true) :: mono.map (fun i => (i, false))]",
        "  mono.map (fun i => [(yv, false), (i, true)]) ++ [(yv, true) :: mono.map (fun i => (i, true))]"
    ],
    "M14_enumeration_drops_true_branch": [
        "  | k + 1 => (allVecs k).map (false :: ·) ++ (allVecs k).map (true :: ·)",
        "  | k + 1 => (allVecs k).map (false :: ·) ++ (allVecs k).map (false :: ·)"
    ],
    "M15_enumeration_count_two": [
        "    (allVecs k).countP (fun v => v == w) = 1",
        "    (allVecs k).countP (fun v => v == w) = 2"
    ],
    "M16_parsimony_drops_forced_z": [
        "      ys = forcedY x p ∧ zs = forcedZ x p ∧ eval x p = false := by",
        "      ys = forcedY x p ∧ eval x p = false := by"
    ],
    "M17_extensions_count_swapped": [
        "      (if eval x p then 0 else 1) := by",
        "      (if eval x p then 1 else 0) := by"
    ],
    "M18_countermodel_x_ext_one": [
        "      (allVecs (2 * 1)).countP (fun w => cnfSat ([false, false] ++ w) (cnf 1 [[0]])) = 2 := by",
        "      (allVecs (2 * 1)).countP (fun w => cnfSat ([false, false] ++ w) (cnf 1 [[0]])) = 1 := by"
    ],
    "M19_countermodel_length_z_forced": [
        "      [false, true] ≠ forcedZ [false] [[0]] := by decide",
        "      [false] ≠ forcedZ [false] [[0]] := by decide"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SignedSumCountMutationTests(unittest.TestCase):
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
            path = tmp / "SignedSumCountMutant.lean"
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
