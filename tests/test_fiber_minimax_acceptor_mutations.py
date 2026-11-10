"""Statement mutations of FiberMinimaxAcceptor that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports `WitnessedDifference.ComponentReports`, resolved through LEAN_PATH.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FiberMinimaxAcceptor.lean"

MUTATIONS = {
    "M1_ceiling_drops_report_only": [
        "theorem verdict_ceiling [DecidableEq B] (p : X → A) (q ev : X → B)\n    (hev : ReportOnly p ev) (x y : X)",
        "theorem verdict_ceiling [DecidableEq B] (p : X → A) (q ev : X → B)\n    (x y : X)"
    ],
    "M2_ceiling_both_wrong": [
        "    ev x ≠ q x ∨ ev y ≠ q y := by\n  if hx",
        "    ev x ≠ q x ∧ ev y ≠ q y := by\n  if hx"
    ],
    "M3_pair_floor_drops_agreement": [
        "theorem pair_floor {Y : Type u} (f ev : Y → Int) (x y : Y) (hev : ev x = ev y) :",
        "theorem pair_floor {Y : Type u} (f ev : Y → Int) (x y : Y) :"
    ],
    "M4_pair_floor_strict": [
        "    qabs (f x - f y) ≤ max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)) := by\n  have h1",
        "    qabs (f x - f y) < max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)) := by\n  have h1"
    ],
    "M5_midpoint_error_drops_upper": [
        "theorem midpoint_error (lo hi t : Int) (h1 : lo ≤ t) (h2 : t ≤ hi) :",
        "theorem midpoint_error (lo hi t : Int) (h1 : lo ≤ t) :"
    ],
    "M6_hitcount_needs_colliding_dropped": [
        "    (hev : ReportOnly p ev) (ps : List (X × X)) (hps : AllColliding p q ps) :\n    hitCount q ev ps = ps.length := by",
        "    (hev : ReportOnly p ev) (ps : List (X × X)) :\n    hitCount q ev ps = ps.length := by"
    ],
    "M7_distinct_drops_disjoint": [
        "    (hev : ReportOnly p ev) (ps : List (X × X)) (hps : AllColliding p q ps)\n    (hdisj : ps.Pairwise Disj) :",
        "    (hev : ReportOnly p ev) (ps : List (X × X)) (hps : AllColliding p q ps) :"
    ],
    "M8_distinct_length_plus_one": [
        "ws.Nodup ∧ ws.length = ps.length ∧",
        "ws.Nodup ∧ ws.length = ps.length + 1 ∧"
    ],
    "M9_countermodel_third_pair_state": [
        "def cmPairs : List (Nat × Nat) := [(0, 1), (1, 2)]",
        "def cmPairs : List (Nat × Nat) := [(0, 1), (3, 2)]"
    ],
    "M10_countermodel_bound_zero": [
        "(∀ w, w ∈ ws → cmEv w ≠ cmQ w) → ws.length ≤ 1",
        "(∀ w, w ∈ ws → cmEv w ≠ cmQ w) → ws.length ≤ 0"
    ],
    "M11_sound_greatest_reversed": [
        "    Sound p Corr S ↔ ∀ y, S y → WholeFiber p Corr y := by",
        "    Sound p Corr S ↔ ∀ y, WholeFiber p Corr y → S y := by"
    ],
    "M12_fixture_correct_both": [
        "(fun b : Bool => b = true) true ∧\n      ∀ S : Unit → Prop, Sound (fun _ : Bool => ()) (fun b : Bool => b = true) S →",
        "(fun b : Bool => b = true) false ∧\n      ∀ S : Unit → Prop, Sound (fun _ : Bool => ()) (fun b : Bool => b = true) S →"
    ],
    "M13_attained_drops_attaining_pair": [
        "    (hx0 : p x0 = a) (hy0 : p y0 = a) (fx0 : f x0 = lo a) (fy0 : f y0 = hi a) :",
        "    (hx0 : p x0 = a) (hy0 : p y0 = a) (fx0 : f x0 = lo a) :"
    ],
    "M14_spread_decreases": [
        "theorem addObs_spread_mono (b : Int × Int) (t : Int) : spread b ≤ spread (addObs b t) := by",
        "theorem addObs_spread_mono (b : Int × Int) (t : Int) : spread (addObs b t) ≤ spread b := by"
    ],
    "M15_addobs_uses_max_for_lo": [
        "def addObs (b : Int × Int) (t : Int) : Int × Int := (min b.1 t, max b.2 t)",
        "def addObs (b : Int × Int) (t : Int) : Int × Int := (max b.1 t, max b.2 t)"
    ],
    "M16_trace_mono_reversed": [
        "    (hsub : ∀ z, z ∈ T → z ∈ T') (h : TraceCollision p q T)",
        "    (hsub : ∀ z, z ∈ T' → z ∈ T) (h : TraceCollision p q T)"
    ],
    "M18_recursion_floor_drops_agree": [
        "    (g : List X → Int) (xs ys : List X)\n    (hF : ReportAgree p xs ys) :\n    qabs (g xs - g ys) ≤",
        "    (g : List X → Int) (xs ys : List X) :\n    qabs (g xs - g ys) ≤"
    ],
    "M19_recursion_ceiling_drops_hne": [
        "(hF : ReportAgree p xs ys) (hne : Q xs ≠ Q ys) :",
        "(hF : ReportAgree p xs ys) :"
    ],
    "M20_refinement_drops_factoring": [
        "    (hfac : ∀ x, r x = h (r' x)) (f : X → Int)",
        "    (f : X → Int)"
    ],
    "M21_postprocessed_ceiling_both": [
        "    E' (f (p x)) ≠ q x ∨ E' (f (p y)) ≠ q y :=",
        "    E' (f (p x)) ≠ q x ∧ E' (f (p y)) ≠ q y :="
    ],
    "M22_streaming_drops_report_only": [
        "    (hev : ReportOnly p ev) (T : List X) (h : TraceCollision p q T) :",
        "    (T : List X) (h : TraceCollision p q T) :"
    ],
    "M23_no_exact_drops_collision": [
        "    (hev : ReportOnly p ev) (hcol : Collision p q) : ¬ ∀ x, ev x = q x := by",
        "    (hev : ReportOnly p ev) : ¬ ∀ x, ev x = q x := by"
    ],
    "M24_wholefiber_def_conjunction": [
        "  ∀ x, p x = y → Corr x\n\n/-- A report-only",
        "  ∀ x, p x = y ∧ Corr x\n\n/-- A report-only"
    ],
    "M17_refinement_fixture_zero_target": [
        "2 ≤ max (qabs (2 * (if true then (2 : Int) else 0) - D ()))",
        "3 ≤ max (qabs (2 * (if true then (2 : Int) else 0) - D ()))"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FiberMinimaxAcceptorMutationTests(unittest.TestCase):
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
            path = tmp / "FiberMinimaxAcceptorMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
