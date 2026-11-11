"""Statement mutations of DecoderMinimax that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports FiberMinimaxAcceptor; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/DecoderMinimax.lean"

MUTATIONS = {
    "M1_floor_drops_report_only": [
        "    (hev : ReportOnlyOn p hs ev) : k * maxWidth p f hs ≤ 2 * worst k f ev hs := by",
        "    : k * maxWidth p f hs ≤ 2 * worst k f ev hs := by"
    ],
    "M2_floor_drops_factor_two": [
        "    (hev : ReportOnlyOn p hs ev) : k * maxWidth p f hs ≤ 2 * worst k f ev hs := by",
        "    (hev : ReportOnlyOn p hs ev) : k * maxWidth p f hs ≤ worst k f ev hs := by"
    ],
    "M3_midpoint_worst_plus_one": [
        "    worst 2 f (fun x => mid p f hs (p x)) hs = maxWidth p f hs := by",
        "    worst 2 f (fun x => mid p f hs (p x)) hs = maxWidth p f hs + 1 := by"
    ],
    "M4_minimax_strict_floor": [
        "        k * maxWidth p f hs ≤ 2 * worst k f ev hs :=\n  ⟨",
        "        k * maxWidth p f hs < 2 * worst k f ev hs :=\n  ⟨"
    ],
    "M5_threshold_drops_nonempty": [
        "(hs : List X) (hne : hs ≠ [])\n    (b : Int) :",
        "(hs : List X)\n    (b : Int) :"
    ],
    "M6_mid_is_twice_hi": [
        "  lo p f hs a + hi p f hs a\n",
        "  2 * hi p f hs a\n"
    ],
    "M7_width_minus_one": [
        "  hi p f hs a - lo p f hs a\n",
        "  hi p f hs a - lo p f hs a - 1\n"
    ],
    "M8_lowOf_takes_max": [
        "  | a :: b :: t => min a (lowOf (b :: t))",
        "  | a :: b :: t => max a (lowOf (b :: t))"
    ],
    "M9_cost_ignores_scale": [
        "  listMax (hs.map (fun x => qabs (k * f x - ev x)))",
        "  listMax (hs.map (fun x => qabs (f x - ev x)))"
    ],
    "M10_legacy_width_30": [
        "    maxWidth sameP legF [0, 1] = 31 ∧ mid sameP legF [0, 1] 0 = 255 ∧",
        "    maxWidth sameP legF [0, 1] = 30 ∧ mid sameP legF [0, 1] 0 = 255 ∧"
    ],
    "M11_legacy_midpoint_256": [
        "    maxWidth sameP legF [0, 1] = 31 ∧ mid sameP legF [0, 1] 0 = 255 ∧",
        "    maxWidth sameP legF [0, 1] = 31 ∧ mid sameP legF [0, 1] 0 = 256 ∧"
    ],
    "M12_distinct_labels_width_31": [
        "    maxWidth distinctP legF [0, 1] = 0 ∧",
        "    maxWidth distinctP legF [0, 1] = 31 ∧"
    ],
    "M13_off_midpoint_equal": [
        "    worst 2 legF (fun _ => 224) [0, 1] = 62 := by",
        "    worst 2 legF (fun _ => 224) [0, 1] = 31 := by"
    ],
    "M14_unlisted_state_within_radius": [
        "      qabs (2 * legF 1 - mid sameP legF [0] (sameP 1)) = 62 := by",
        "      qabs (2 * legF 1 - mid sameP legF [0] (sameP 1)) = 0 := by"
    ],
    "M15_mid_error_drops_listed": [
        "(x : X) (hx : x ∈ hs) :\n    qabs (2 * f x - mid",
        "(x : X) :\n    qabs (2 * f x - mid"
    ],
    "M16_pair_bound_drops_same_report": [
        "    (hx : x ∈ hs) (hy : y ∈ hs) (hxy : p x = p y) :\n    qabs",
        "    (hx : x ∈ hs) (hy : y ∈ hs) :\n    qabs"
    ],
    "M17_scaled_pair_floor_drops_agreement": [
        "(x y : Y)\n    (hev : ev x = ev y) :\n    k * qabs",
        "(x y : Y) :\n    k * qabs"
    ],
    "M18_legacy_fixture_targets_flipped": [
        "def legF (n : Nat) : Int := if n = 0 then 112 else 143",
        "def legF (n : Nat) : Int := if n = 0 then 112 else 144"
    ],
    "M19_witness_gap_plus_one": [
        "p x = p y ∧ f y - f x = maxWidth p f hs := by",
        "p x = p y ∧ f y - f x = maxWidth p f hs + 1 := by"
    ],
    "M20_state_reader_report_only": [
        "      ¬ ReportOnlyOn sameP [0, 1] (fun x => 2 * legF x) := by",
        "      ReportOnlyOn sameP [0, 1] (fun x => 2 * legF x) := by"
    ],
    "M21_bounds_attained_drops_listed": [
        "(x : X) (hx : x ∈ hs) :\n    ∃ y0 y1",
        "(x : X) :\n    ∃ y0 y1"
    ],
    "M22_decoder_floor_doubled_scale": [
        "    k * maxWidth p f hs ≤ 2 * worst k f (fun x => D (p x)) hs :=",
        "    2 * k * maxWidth p f hs ≤ 2 * worst k f (fun x => D (p x)) hs :="
    ],
    "M23_empty_threshold_zero": [
        "      ¬ maxWidth sameP legF [] ≤ -1 :=",
        "      ¬ maxWidth sameP legF [] ≤ 0 :="
    ],
    "M24_witness_drops_nonempty": [
        "(hs : List X) (hne : hs ≠ []) :\n    ∃ x y",
        "(hs : List X) :\n    ∃ x y"
    ],
    "M25_empty_width_one": [
        "maxWidth p f ([] : List X) = 0 := rfl",
        "maxWidth p f ([] : List X) = 1 := rfl"
    ],
    "M26_highOf_takes_min": [
        "  | a :: b :: t => max a (highOf (b :: t))",
        "  | a :: b :: t => min a (highOf (b :: t))"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DecoderMinimaxMutationTests(unittest.TestCase):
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
            path = tmp / "DecoderMinimaxMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
