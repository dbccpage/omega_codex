"""Statement mutations of PrefixThreads that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a
stated fact becomes false. A mutation that still compiles means the module did not carry
the content it claims. Gated like the other real-Lean mutation tests. The module imports
WitnessedDifference.ObserverResolution, so the mutants compile with plain `lean` against
the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/PrefixThreads.lean"

MUTATIONS = {
    "M1_eventual_family_reads_one_at_scale_two": [
        "  fun _ => if n = 1 then 1 else 0\n",
        "  fun _ => if n = 2 then 1 else 0\n"
    ],
    "M2_orbit_bound_strict": [
        "    ∃ i k, 0 < k ∧ i + k ≤ n ∧ ∀ t, orbit g x (i + k + t) = orbit g x (i + t) := by\n",
        "    ∃ i k, 0 < k ∧ i + k < n ∧ ∀ t, orbit g x (i + k + t) = orbit g x (i + t) := by\n"
    ],
    "M3_cycle_lower_bound_off_by_one": [
        "    (h : ∀ t, orbit (cyc n) 0 (i + k + t) = orbit (cyc n) 0 (i + t)) : n ≤ i + k := by\n",
        "    (h : ∀ t, orbit (cyc n) 0 (i + k + t) = orbit (cyc n) 0 (i + t)) : n + 1 ≤ i + k := by\n"
    ],
    "M4_cycle_wraps_to_one": [
        "def cyc (n y : Nat) : Nat := if y + 1 = n then 0 else y + 1\n",
        "def cyc (n y : Nat) : Nat := if y + 1 = n then 1 else y + 1\n"
    ],
    "M5_twin_fixture_hi_tail_one": [
        "(twinHi 2 0 (fun _ => 0) 0 (by decide) 2 = 0) ∧\n",
        "(twinHi 2 0 (fun _ => 0) 0 (by decide) 2 = 1) ∧\n"
    ],
    "M6_valuation_fixture_hi_off_by_one": [
        "    dval 2 (twinHi 2 0 (fun _ => 0) 0 (by decide)) 3 = 4 := by\n",
        "    dval 2 (twinHi 2 0 (fun _ => 0) 0 (by decide)) 3 = 5 := by\n"
    ],
    "M7_valuation_difference_two": [
        "    dval c (twinHi c p w a ha) (p + 1 + k) = dval c (twinLo c p w a ha) (p + 1 + k) + 1 := by\n",
        "    dval c (twinHi c p w a ha) (p + 1 + k) = dval c (twinLo c p w a ha) (p + 1 + k) + 2 := by\n"
    ],
    "M8_upper_twin_not_incremented": [
        "else if i = p then ⟨a + 1, ha⟩ else",
        "else if i = p then ⟨a, by omega⟩ else"
    ],
    "M9_shift_window_three_prefix_collapsed": [
        "    ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 3) :=\n",
        "    ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 1) :=\n"
    ],
    "M10_shift_prefix_unshifted": [
        "  fun i => toSeq t (i.1 + 1)\n",
        "  fun i => toSeq t i.1\n"
    ],
    "M11_succ_orbit_off_by_one": [
        "theorem orbit_succ (t : Nat) : orbit (fun y => y + 1) 0 t = t := by\n",
        "theorem orbit_succ (t : Nat) : orbit (fun y => y + 1) 0 t = t + 1 := by\n"
    ],
    "M12_step_applied_twice": [
        "  fun i => F (w i)\n",
        "  fun i => F (F (w i))\n"
    ],
    "M13_toSeq_reads_entry_zero": [
        "  t.1 (i + 1) ⟨i, Nat.lt_succ_self i⟩\n",
        "  t.1 (i + 1) ⟨0, Nat.zero_lt_succ i⟩\n"
    ],
    "M14_list_shift_window_three": [
        "    ¬ ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 2) := by\n",
        "    ¬ ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 3) := by\n"
    ],
    "M15_restrict_even_reads_odd_scale": [
        "  ⟨fun m => t.1 (2 * m), fun m => by\n",
        "  ⟨fun m => t.1 (2 * m + 1), fun m => by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PrefixThreadsMutationTests(unittest.TestCase):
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
            path = tmp / "PrefixThreadsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
