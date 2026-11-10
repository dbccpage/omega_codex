"""Statement mutations of DetectorAdmissionLemmas that must fail to compile.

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
SOURCE = ROOT / "lean4/WitnessedDifference/DetectorAdmissionLemmas.lean"

MUTATIONS = {
    "M1_sound_iff_reversed": [
        "(∀ S : List U, soundOn P E S) ↔ (∀ x, E x = true → P x = true)",
        "(∀ S : List U, soundOn P E S) ↔ (∀ x, P x = true → E x = true)"
    ],
    "M2_never_rejects_reversed": [
        "(∀ S : List U, keepsHarmless P E S) ↔ (∀ x, P x = true → E x = true)",
        "(∀ S : List U, keepsHarmless P E S) ↔ (∀ x, E x = true → P x = true)"
    ],
    "M3_both_iff_wrong_side": [
        "      (∀ x, E x = P x) := by\n  constructor\n  · intro ⟨h1, h2⟩ x",
        "      (∀ x, E x = true) := by\n  constructor\n  · intro ⟨h1, h2⟩ x"
    ],
    "M4_admits_flipped": [
        "def admits (P : U → Bool) (S : List U) : Prop := ∀ x, x ∈ S → P x = false",
        "def admits (P : U → Bool) (S : List U) : Prop := ∀ x, x ∈ S → P x = true"
    ],
    "M5_zero_fp_dropped_hyp": [
        "(d : U → Bool) (S : List U)\n    (h : admits d S) : falsePositives d S = 0",
        "(d : U → Bool) (S : List U)\n    : falsePositives d S = 0"
    ],
    "M6_countermodel_count": [
        "falsePositives executedNoWitness [Rec.bareClaim] = 1",
        "falsePositives executedNoWitness [Rec.bareClaim] = 0"
    ],
    "M7_tables_differ_cell_widened": [
        "(a = false ∧ ∃ s, o = some s ∧ isSevere s = true) := by\n  cases a with",
        "(a = false ∧ ∃ s, o = some s) := by\n  cases a with"
    ],
    "M8_current_s2_only_lockdown": [
        "  | false, some _ => .diagnosticOnly\n",
        "  | false, some _ => .defensiveLockdown\n"
    ],
    "M9_reach_current_low_medium_only": [
        "((∃ m, 0 < m ∧ g m = none) ∨ (∃ s, g 0 = some s)) := by\n  constructor\n  · intro ⟨m, h⟩\n    cases m with\n    | zero =>\n      rw [derived_decision_zero] at h\n      cases hg : g 0 with\n      | none => rw [hg] at h; exact Decision.noConfusion h\n      | some s => exact Or.inr ⟨s, rfl⟩",
        "((∃ m, 0 < m ∧ g m = none) ∨ (∃ s, g 0 = some s ∧ isSevere s = false)) := by\n  constructor\n  · intro ⟨m, h⟩\n    cases m with\n    | zero =>\n      rw [derived_decision_zero] at h\n      cases hg : g 0 with\n      | none => rw [hg] at h; exact Decision.noConfusion h\n      | some s => exact Or.inr ⟨s, rfl, rfl⟩"
    ],
    "M10_baseline_reach_any_severity": [
        "(∃ s, g 0 = some s ∧ isSevere s = false)) := by\n  constructor\n  · intro ⟨m, h⟩\n    cases m with\n    | zero =>\n      rw [derived_decision_zero] at h\n      cases hg : g 0 with\n      | none => rw [hg] at h; exact Decision.noConfusion h\n      | some s =>\n        rw [hg] at h\n        refine",
        "(∃ s, g 0 = some s)) := by\n  constructor\n  · intro ⟨m, h⟩\n    cases m with\n    | zero =>\n      rw [derived_decision_zero] at h\n      cases hg : g 0 with\n      | none => rw [hg] at h; exact Decision.noConfusion h\n      | some s =>\n        rw [hg] at h\n        refine"
    ],
    "M11_two_outcomes_wrong_both": [
        "  if isSevere s then .quarantined else .defensiveLockdown",
        "  if isSevere s then .quarantined else .diagnosticOnly"
    ],
    "M12_hill_drops_p_le_q": [
        "(hpq : p ≤ q) :\n    hillFires p q K n S ↔ p * K ^ n ≤ (q - p) * S ^ n",
        "(hpq : 1 ≤ 1) :\n    hillFires p q K n S ↔ p * K ^ n ≤ (q - p) * S ^ n"
    ],
    "M13_hill_half_drops_n": [
        "(K n S : Nat) (hn : 1 ≤ n) : hillFires 1 2 K n S ↔ K ≤ S",
        "(K n S : Nat) : hillFires 1 2 K n S ↔ K ≤ S"
    ],
    "M14_hill_half_wrong_dir": [
        "hillFires 1 2 K n S ↔ K ≤ S",
        "hillFires 1 2 K n S ↔ S ≤ K"
    ],
    "M15_hill_one_drops_K": [
        "(q K n S : Nat) (hq : 0 < q) (hK : 0 < K) :\n    ¬ hillFires q q K n S",
        "(q K n S : Nat) (hq : 0 < q) :\n    ¬ hillFires q q K n S"
    ],
    "M16_hill_def_flipped": [
        "p * (K ^ n + S ^ n) ≤ q * S ^ n",
        "p * (K ^ n + S ^ n) < q * S ^ n"
    ],
    "M17_sensor_needs_member": [
        "(hx : x ∈ xs) (hK : K ≤ x) : hillFires 1 2 K n xs.sum",
        "(hK : K ≤ x) : hillFires 1 2 K n xs.sum"
    ],
    "M18_baseline_two_outcomes_not_distinct": [
        "bothOutcome σ ≠ .tolerated := by\n  refine ⟨fun m => ?_, rfl, rfl, ?_⟩",
        "bothOutcome σ = .tolerated := by\n  refine ⟨fun m => ?_, rfl, rfl, ?_⟩"
    ],
    "M19_admitBool_wrong_value": [
        "admitBool d S = true ↔ admits d S",
        "admitBool d S = false ↔ admits d S"
    ],
    "M20_hill_monotone_reversed": [
        "(hS : S ≤ S')",
        "(hS : S' ≤ S)"
    ],
    "M21_bounded_count_strict": [
        "(hT : T ≤ xs.sum) : T ≤ posCount xs * u",
        "(hT : T ≤ xs.sum) : T + 1 ≤ posCount xs * u"
    ],
    "M22_sum_le_drops_cap": [
        "(hu : ∀ x, x ∈ xs → x ≤ u) :\n    xs.sum ≤ posCount xs * u",
        "(hu : True) :\n    xs.sum ≤ posCount xs * u"
    ],
    "M23_hill_zero_threshold_one": [
        "hillFires 0 q K n S := by",
        "hillFires 1 q K n S := by"
    ],
    "M24_zero_fp_iff_one": [
        "falsePositives d S = 0 ↔ admits d S := by",
        "falsePositives d S = 1 ↔ admits d S := by"
    ],
    "M25_agree_drops_hyp": [
        "(h : ¬ (a = false ∧ ∃ s, o = some s ∧ isSevere s = true)) :\n    gateBaseline a o = gateCurrent a o :=",
        "(h : True) :\n    gateBaseline a o = gateCurrent a o :="
    ],
    "M26_derived_pos_drops_hyp": [
        "(m : Nat) (h : 0 < m) :\n    derived tbl g m = tbl true (g m)",
        "(m : Nat) :\n    derived tbl g m = tbl true (g m)"
    ],
    "M27_self_panel_sound_extra": [
        "soundOn d d S :=",
        "soundOn d d S ∧ fires d S :="
    ],
    "M28_one_fewer_fixture": [
        "∀ x, x ≤ 3 → ¬ hillFires 1 2 5 1 [x].sum",
        "∀ x, x ≤ 5 → ¬ hillFires 1 2 5 1 [x].sum"
    ],
    "M29_every_threshold_drops_pq": [
        "(p q K n x : Nat) (xs : List Nat) (hpq : p ≤ q)\n",
        "(p q K n x : Nat) (xs : List Nat)\n"
    ],
    "M30_poscount_counts_zeros": [
        "def posCount (xs : List Nat) : Nat := (xs.filter (fun x => decide (0 < x))).length",
        "def posCount (xs : List Nat) : Nat := xs.length"
    ],
    "M31_attained_wrong_count": [
        "posCount (List.replicate ((K + u - 1) / u) u) = (K + u - 1) / u := by",
        "posCount (List.replicate ((K + u - 1) / u) u) = (K + u - 1) / u + 1 := by"
    ],
    "M32_attained_drops_pos_u": [
        "(hu : 0 < u) :\n    hillFires 1 2 K n (List.replicate",
        "(hu : True) :\n    hillFires 1 2 K n (List.replicate"
    ],
    "M33_zero_padding_count": [
        "posCount [3, 2, 0, 0] = 2",
        "posCount [3, 2, 0, 0] = 4"
    ],
    "M34_hill_half_bounded_drops_hu": [
        "(hu : ∀ x, x ∈ xs → x ≤ u) (h : hillFires 1 2 K n xs.sum) : K",
        "(h : hillFires 1 2 K n xs.sum) : K"
    ],
    "M35_minimum_off_by_one": [
        "(hu : ∀ x, x ∈ xs → x ≤ u) (h : hillFires 1 2 K n xs.sum) :\n    (K + u - 1) / u ≤ posCount xs",
        "(hu : ∀ x, x ∈ xs → x ≤ u) (h : hillFires 1 2 K n xs.sum) :\n    (K + u) / u ≤ posCount xs"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DetectorAdmissionLemmasMutationTests(unittest.TestCase):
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
            path = tmp / "DetectorAdmissionLemmasMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
