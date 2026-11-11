"""Statement mutations of FaultToleranceRecurrences that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module is core-only and imports nothing; LEAN_PATH points at the library build
for uniformity with the other mutation tests.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/FaultToleranceRecurrences.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_queue_dichotomy_strict_drift": [
        "theorem bounded_iff (d q0 : Int) : Bounded d q0 ↔ d ≤ 0 := by",
        "theorem bounded_iff (d q0 : Int) : Bounded d q0 ↔ d < 0 := by"
    ],
    "M2_net_rate_strict": [
        "    Bounded (rateDrift L G H Mu) Q ↔ H * L ≤ (H - G) * Mu := by",
        "    Bounded (rateDrift L G H Mu) Q ↔ H * L < (H - G) * Mu := by"
    ],
    "M3_no_supply_slope_drops_denominator": [
        "    (t : Nat) : backlog (rateDrift (D * L) G H (K * 0)) Q t = Q + (t : Int) * (H * (D * L)) := by",
        "    (t : Nat) : backlog (rateDrift (D * L) G H (K * 0)) Q t = Q + (t : Int) * (H * L) := by"
    ],
    "M4_nonneg_start_countermodel_flipped": [
        "theorem backlog_linear_needs_nonneg_start : backlog 1 (-5) 1 ≠ -5 + ((1 : Nat) : Int) * 1 := by",
        "theorem backlog_linear_needs_nonneg_start : backlog 1 (-5) 1 = -5 + ((1 : Nat) : Int) * 1 := by"
    ],
    "M5_linear_recurrence_gain_below_one": [
        "theorem lin_ge_initial {A B : Nat} (hBA : B ≤ A) (P F k : Nat) :",
        "theorem lin_ge_initial {A B : Nat} (hBA : A ≤ B) (P F k : Nat) :"
    ],
    "M6_closed_form_wrong_exponent": [
        "theorem conc_closed (C P k : Nat) : C * sqRec (fun _ => C) P k = (C * P) ^ (2 ^ k) := by",
        "theorem conc_closed (C P k : Nat) : C * sqRec (fun _ => C) P k = (C * P) ^ (2 * k) := by"
    ],
    "M7_half_bound_one_level_too_strong": [
        "    C * sqRec (fun _ => C) P k * 2 ^ (2 ^ k) ≤ E * sqRec (fun _ => E) F k := by",
        "    C * sqRec (fun _ => C) P k * 2 ^ (2 ^ k + 1) ≤ E * sqRec (fun _ => E) F k := by"
    ],
    "M8_bernoulli_doubled_slope": [
        "    E * sqRec (fun _ => E) F k * (E * F + 2 ^ k * (C * P - E * F)) ≤",
        "    E * sqRec (fun _ => E) F k * (E * F + 2 ^ (k + 1) * (C * P - E * F)) ≤"
    ],
    "M9_threshold_includes_fixed_point": [
        "    TendsToZero (sqRec (fun _ => C) P) (sqRec (fun _ => E) F) ↔ C * P < E * F := by",
        "    TendsToZero (sqRec (fun _ => C) P) (sqRec (fun _ => E) F) ↔ C * P ≤ E * F := by"
    ],
    "M10_amp_criterion_single_exponential": [
        "  ∃ U : Nat, ∀ k, sqRec C 1 k ≤ sqRec E 1 k * U ^ (2 ^ k)",
        "  ∃ U : Nat, ∀ k, sqRec C 1 k ≤ sqRec E 1 k * U ^ k"
    ],
    "M11_pos_den_countermodel_flipped": [
        "    AmpBounded (fun _ => 0) (fun _ => 0) ∧ ¬ RegionNonempty (fun _ => 0) (fun _ => 0) := by",
        "    AmpBounded (fun _ => 0) (fun _ => 0) ∧ RegionNonempty (fun _ => 0) (fun _ => 0) := by"
    ],
    "M12_dexp_base_one_allowed": [
        "    (han : 1 ≤ an) (hb : bd < bn)\n    (hge : ∀ k, an * bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k)) : ¬ AmpBounded C E := by",
        "    (han : 1 ≤ an) (hb : bd ≤ bn)\n    (hge : ∀ k, an * bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k)) : ¬ AmpBounded C E := by"
    ],
    "M13_viability_supply_strict": [
        "      (H * L * D ≤ R * ((H - G) * K) ∧ AmpBounded C E) := by",
        "      (H * L * D < R * ((H - G) * K) ∧ AmpBounded C E) := by"
    ],
    "M14_bounded_overhead_threshold_at_one": [
        "    (hC : ∀ k, Dd * C k ≤ Dn * E k) {P F : Nat} (hth : max Dn Dd * P < Dd * F) :",
        "    (hC : ∀ k, Dd * C k ≤ Dn * E k) {P F : Nat} (hth : max Dn Dd * P ≤ Dd * F) :"
    ],
    "M15_pair_count_mono_reversed": [
        "theorem pairCount_mono {a b : Nat} (hab : a ≤ b) : pairCount a ≤ pairCount b :=",
        "theorem pairCount_mono {a b : Nat} (hab : b ≤ a) : pairCount a ≤ pairCount b :="
    ],
    "M16_level_error_ge_reversed_profile": [
        "    (hrec : ∀ k, C k * (x k) ^ 2 * y (k + 1) ≤ x (k + 1) * (E k * (y k) ^ 2)) (k : Nat) :\n    sqRec C (x 0) k * y k ≤ x k * sqRec E (y 0) k := by",
        "    (hrec : ∀ k, x (k + 1) * (E k * (y k) ^ 2) ≤ C k * (x k) ^ 2 * y (k + 1)) (k : Nat) :\n    sqRec C (x 0) k * y k ≤ x k * sqRec E (y 0) k := by"
    ],
    "M17_bounded_overhead_threshold_drops_max": [
        "    (hC : ∀ k, Dd * C k ≤ Dn * E k) (k : Nat) :\n    sqRec C 1 k * max Dn Dd * Dd ^ (2 ^ k) ≤ sqRec E 1 k * (max Dn Dd) ^ (2 ^ k) * Dd := by",
        "    (hC : ∀ k, Dd * C k ≤ Dn * E k) (k : Nat) :\n    sqRec C 1 k * max Dn Dd * Dd ^ (2 ^ k) ≤ sqRec E 1 k * Dn ^ (2 ^ k) * Dd := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FaultToleranceRecurrencesMutationTests(unittest.TestCase):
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
            path = tmp / "FaultToleranceRecurrencesMutant.lean"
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
