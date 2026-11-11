"""Statement mutations of F2WitnessTrichotomy that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports FiniteWindowObstruction; each copy is compiled with `lake env lean`,
so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a fixture; all refutations are appended to the unmutated
  module and must compile with no `sorry`. This shows the mutated statement is false,
  independently of why the mutated proof script stops (for a dropped hypothesis, at the
  first use of its name).
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/F2WitnessTrichotomy.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_separator_sound_drops_kernel": (
        "(hz : Zero n (applyT A m z)) (hp : dot m a z = true) :",
        "(hp : dot m a z = true) :",
        "separator_sound", "refute"),
    "M2_adjoint_without_transpose": (
        "dot m (apply A n x) z = dot n x (applyT A m z) := by",
        "dot m (apply A n x) z = dot n x (apply A m z) := by",
        "dot_apply", "refute"),
    "M3_duality_without_transpose": (
        "¬ ∃ z : Vec, Zero n (applyT A m z) ∧ dot m a z = true := by",
        "¬ ∃ z : Vec, Zero n (apply A m z) ∧ dot m a z = true := by",
        "image_iff_no_separator", "refute"),
    "M4_chain_apply_drops_chain_law": (
        "theorem chain_apply (B : Board) (h : ChainLaw B) (l : Vec) :",
        "theorem chain_apply (B : Board) (l : Vec) :",
        "chain_apply", "refute"),
    "M5_curvature_not_exact_drops_chain_law": (
        "theorem curvature_not_exact (B : Board) (h : ChainLaw B) (a : Vec)",
        "theorem curvature_not_exact (B : Board) (a : Vec)",
        "curvature_not_exact", "refute"),
    "M6_syndrome_invariance_drops_chain_law": (
        "theorem syndrome_gauge_invariant (B : Board) (h : ChainLaw B) (a l : Vec) :",
        "theorem syndrome_gauge_invariant (B : Board) (a l : Vec) :",
        "syndrome_gauge_invariant", "refute"),
    "M7_flat_invariance_drops_chain_law": (
        "theorem flat_gauge_invariant (B : Board) (h : ChainLaw B) (a l : Vec) :",
        "theorem flat_gauge_invariant (B : Board) (a l : Vec) :",
        "flat_gauge_invariant", "refute"),
    "M8_unit_repair_cost_two": (
        "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :\n    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤",
        "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :\n    (∀ u : Vec, GaugeExact B (vadd a u) → 2 ≤",
        "unit_repair_min", "refute"),
    "M9_unit_repair_drops_non_exact": (
        "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :",
        "(hw : wt B.nE a = 1) :",
        "unit_repair_min", "refute"),
    "M10_globalH1_readout_without_non_exact": (
        "(classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a ∧ ¬ GaugeExact B a := by",
        "(classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a := by",
        "kind_globalH1_iff", "refute"),
    "M11_separator_sector_not_closed": (
        "(Flat B a ∧ ∃ z, IsSeparator B a z) :=",
        "(¬ Flat B a ∧ ∃ z, IsSeparator B a z) :=",
        "witness_trichotomy", "refute"),
    "M12_torus_class_readout_swapped": (
        "classReadout logicalX = (true, false)",
        "classReadout logicalX = (false, true)",
        "torus_terminal_inadequate", "decide"),
    "M13_torus_z_separator_not_in_kernel": (
        "def sepZ : Vec := vec [0, 0, 0, 0, 1, 0, 1, 0]",
        "def sepZ : Vec := vec [0, 0, 0, 0, 1, 1, 0, 0]",
        "torus_z_separator", "decide"),
    "M14_torus_face_breaks_chain_law": (
        "[[1, 0, 1, 0, 1, 1, 0, 0], [0, 1",
        "[[1, 1, 1, 0, 1, 1, 0, 0], [0, 1",
        "torus_chain", "decide"),
    "M15_loop_separator_wrong": (
        "IsSeparator loop (vec [1, 1, 1]) (vec [1, 1, 1])",
        "IsSeparator loop (vec [1, 1, 1]) (vec [1, 1, 0])",
        "loop_separator", "decide"),
    "M16_overlap_on_valid_board": (
        "¬ Flat badBoard (vec [1, 0, 1])",
        "¬ Flat triangle (vec [1, 0, 1])",
        "badBoard_sectors_overlap", "decide"),
    "M17_simplex_dimension_wrong": (
        "(15, 6) := by decide",
        "(15, 5) := by decide",
        "simplex_dims", "decide"),
    "M18_triangle_edge_wrong": (
        "def triD0 : Mat := ofRows [[1, 1, 0], [0, 1, 1], [1, 0, 1]]",
        "def triD0 : Mat := ofRows [[1, 1, 0], [0, 1, 1], [1, 1, 0]]",
        "triangle_chain", "decide"),
    "M19_simplex_packet_cost_two": (
        "wt (simplexBoard k).nE u = 1",
        "wt (simplexBoard k).nE u = 2",
        "simplex_packets", "refute"),
    "M20_unit_packet_drops_chain_law": (
        "theorem unit_packet (B : Board) (h : ChainLaw B) (a : Vec)",
        "theorem unit_packet (B : Board) (a : Vec)",
        "unit_packet", "refute"),
    "M21_separator_sound_drops_pairing": (
        "(hz : Zero n (applyT A m z)) (hp : dot m a z = true) :",
        "(hz : Zero n (applyT A m z)) :",
        "separator_sound", "refute"),
    "M22_unit_repair_drops_weight_one": (
        "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :",
        "(hne : ¬ GaugeExact B a) :",
        "unit_repair_min", "refute"),
    "M23_kind_invariance_arbitrary_shift": (
        "(classify B (vadd a (apply B.d0 B.nV l))).kind = (classify B a).kind := by",
        "(classify B (vadd a l)).kind = (classify B a).kind := by",
        "kind_gauge_invariant", "refute"),
    "M24_sectors_exclusive_drops_chain_law": (
        "theorem sectors_exclusive (B : Board) (h : ChainLaw B) (a : Vec) :",
        "theorem sectors_exclusive (B : Board) (a : Vec) :",
        "sectors_exclusive", "refute"),
    "M25_window_closed_residual_without_separator": (
        "      Flat B a.1 ∧ ∃ z, IsSeparator B a.1 z := by",
        "      Flat B a.1 := by",
        "window_closedResidual_iff", "refute"),
    "M26_local_curvature_readout_flat": (
        "↔ ChainLaw B ∧ ¬ Flat B a := by",
        "↔ ChainLaw B ∧ Flat B a := by",
        "kind_localCurvature_iff", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_separator_sound_drops_kernel": """
example (H : ∀ (A : Mat) (m n : Nat) (a z : Vec), dot m a z = true →
    ¬ ∃ l : Vec, Agree m (apply A n l) a) : False :=
  H (fun _ _ => true) 1 1 (vec [1]) (vec [1]) (by decide) ⟨vec [1], by decide⟩
""",
    "M2_adjoint_without_transpose": """
example (H : ∀ (A : Mat) (m n : Nat) (x z : Vec),
    dot m (apply A n x) z = dot n x (apply A m z)) : False :=
  absurd (H (ofRows [[0, 1], [0, 0]]) 2 2 (vec [0, 1]) (vec [1, 0])) (by decide)
""",
    "M3_duality_without_transpose": """
example (H : ∀ (A : Mat) (m n : Nat) (a : Vec), (∃ l : Vec, Agree m (apply A n l) a) ↔
    ¬ ∃ z : Vec, Zero n (apply A m z) ∧ dot m a z = true) : False := by
  obtain ⟨l, hl⟩ := (H (ofRows [[0, 1], [0, 0]]) 2 2 (vec [0, 1])).2 (by
    rintro ⟨z, hz, hp⟩
    have h0 := hz 0 (by decide)
    revert h0 hp
    show xor (xor false (false && z 0)) (true && z 1) = true →
      xor (xor false (false && z 0)) (true && z 1) = false → False
    cases z 1 <;> cases z 0 <;> decide)
  have h1 := hl 1 (by decide)
  revert h1
  show xor (xor false (false && l 0)) (false && l 1) = true → False
  cases l 0 <;> cases l 1 <;> decide
""",
    "M4_chain_apply_drops_chain_law": """
example (H : ∀ (B : Board) (l : Vec), Zero B.nF (apply B.d1 B.nE (apply B.d0 B.nV l))) :
    False := absurd (H badBoard (vec [1, 0, 0]) 0 (by decide)) (by decide)
""",
    "M5_curvature_not_exact_drops_chain_law": """
example (H : ∀ (B : Board) (a : Vec), ¬ Flat B a → ¬ GaugeExact B a) : False :=
  H badBoard _ badBoard_sectors_overlap.2 badBoard_sectors_overlap.1
""",
    "M6_syndrome_invariance_drops_chain_law": """
example (H : ∀ (B : Board) (a l : Vec),
    Agree B.nF (syndrome B (vadd a (apply B.d0 B.nV l))) (syndrome B a)) : False :=
  absurd (H badBoard (vec [0, 0, 0]) (vec [1, 0, 0]) 0 (by decide)) (by decide)
""",
    "M7_flat_invariance_drops_chain_law": """
example (H : ∀ (B : Board) (a l : Vec),
    Flat B (vadd a (apply B.d0 B.nV l)) ↔ Flat B a) : False :=
  absurd ((H badBoard (vec [0, 0, 0]) (vec [1, 0, 0])).2 (by decide)) (by decide)
""",
    "M8_unit_repair_cost_two": """
example (H : ∀ (B : Board) (a : Vec), ¬ GaugeExact B a → wt B.nE a = 1 →
    (∀ u : Vec, GaugeExact B (vadd a u) → 2 ≤ wt B.nE u) ∧
      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1) : False :=
  absurd ((H triangle (vec [1, 0, 0])
    (curvature_not_exact triangle triangle_chain _ (by decide)) (by decide)).1
    (vec [1, 0, 0]) ⟨vec [0, 0, 0], by decide⟩) (by decide)
""",
    "M9_unit_repair_drops_non_exact": """
example (H : ∀ (B : Board) (a : Vec), wt B.nE a = 1 →
    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧
      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1) : False :=
  absurd ((H ⟨1, 1, 0, fun _ _ => true, fun _ _ => false⟩ (vec [1]) (by decide)).1
    (fun _ => false) ⟨vec [1], by decide⟩) (by decide)
""",
    "M10_globalH1_readout_without_non_exact": """
example (H : ∀ (B : Board) (a : Vec),
    (classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a) : False := by
  have h := (H triangle (vec [1, 0, 1])).2 ⟨triangle_chain, by decide⟩
  rw [triangle_coboundary_exact] at h
  cases h
""",
    "M11_separator_sector_not_closed": """
example (H : ∀ (B : Board) (a : Vec), ¬ Flat B a ∨ (∃ l, Agree B.nE (apply B.d0 B.nV l) a) ∨
    (¬ Flat B a ∧ ∃ z, IsSeparator B a z)) : False := by
  have hf : Flat loop (vec [1, 1, 1]) := by decide
  rcases H loop (vec [1, 1, 1]) with h | h | h
  · exact h hf
  · exact separator_not_exact _ _ _ loop_separator h
  · exact h.1 hf
""",
    "M19_simplex_packet_cost_two": """
example (H : (∀ u : Vec, GaugeExact (simplexBoard 1) (vadd e0 u) → 1 ≤ wt (simplexBoard 1).nE u) ∧
    ∃ u : Vec, GaugeExact (simplexBoard 1) (vadd e0 u) ∧ Flat (simplexBoard 1) (vadd e0 u) ∧
      wt (simplexBoard 1).nE u = 2) : False := by
  obtain ⟨u, _, hf, hw⟩ := H.2
  have h0 := hf 0 (by decide)
  revert h0 hw
  show wt 3 u = 2 → bsum 3 (fun e => true && xor (decide (e = 0)) (u e)) = false → False
  simp only [bsum, wt]
  cases u 0 <;> cases u 1 <;> cases u 2 <;> decide
""",
    "M20_unit_packet_drops_chain_law": """
example (H : ∀ (B : Board) (a : Vec), ¬ Flat B a → wt B.nE a = 1 →
    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧
      ∃ u : Vec, GaugeExact B (vadd a u) ∧ Flat B (vadd a u) ∧ wt B.nE u = 1) : False :=
  absurd ((H ⟨1, 1, 1, fun _ _ => true, fun _ _ => true⟩ (vec [1]) (by decide) (by decide)).1
    (fun _ => false) ⟨vec [1], by decide⟩) (by decide)
""",
    "M21_separator_sound_drops_pairing": """
example (H : ∀ (A : Mat) (m n : Nat) (a z : Vec), Zero n (applyT A m z) →
    ¬ ∃ l : Vec, Agree m (apply A n l) a) : False :=
  H (fun _ _ => true) 1 1 (vec [0]) (fun _ => false) (by decide) ⟨fun _ => false, by decide⟩
""",
    "M22_unit_repair_drops_weight_one": """
example (H : ∀ (B : Board) (a : Vec), ¬ GaugeExact B a →
    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧
      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1) : False := by
  have hne : ¬ GaugeExact ⟨0, 2, 0, fun _ _ => false, fun _ _ => false⟩ (vec [1, 1]) := by
    rintro ⟨l, hl⟩
    exact Bool.false_ne_true (hl 0 (by decide))
  obtain ⟨u, ⟨l, hl⟩, hw⟩ := (H _ _ hne).2
  have h0 := hl 0 (by decide)
  have h1 := hl 1 (by decide)
  revert h0 h1 hw
  show wt 2 u = 1 → false = xor true (u 0) → false = xor true (u 1) → False
  simp only [wt]
  cases u 0 <;> cases u 1 <;> decide
""",
    "M23_kind_invariance_arbitrary_shift": """
example (H : ∀ (B : Board) (a l : Vec), (classify B (vadd a l)).kind = (classify B a).kind) :
    False := by
  have h1 := H triangle (vec [1, 0, 1]) (vec [1, 1, 1])
  have e2 : (classify triangle (vadd (vec [1, 0, 1]) (vec [1, 1, 1]))).kind = .localCurvature :=
    (kind_localCurvature_iff _ _).mpr ⟨triangle_chain, by decide⟩
  rw [triangle_coboundary_exact, e2] at h1
  cases h1
""",
    "M24_sectors_exclusive_drops_chain_law": """
example (H : ∀ (B : Board) (a : Vec), ¬ (¬ Flat B a ∧ GaugeExact B a) ∧
    ¬ (GaugeExact B a ∧ ∃ z, IsSeparator B a z)) : False :=
  (H badBoard _).1 ⟨badBoard_sectors_overlap.2, badBoard_sectors_overlap.1⟩
""",
    "M25_window_closed_residual_without_separator": """
example (H : ∀ (B : Board) (h : ChainLaw B) (a : SVec B.nE),
    FiniteWindowObstruction.ClosedResidual (window B h) a ↔ Flat B a.1) : False := by
  obtain ⟨_, hne⟩ := (H triangle triangle_chain (svCarrier 3).zero).2 (by decide)
  exact hne ((window_exact_iff triangle triangle_chain _).2 ⟨fun _ => false, by decide⟩)
""",
    "M26_local_curvature_readout_flat": """
example (H : ∀ (B : Board) (a : Vec),
    (classify B a).kind = .localCurvature ↔ ChainLaw B ∧ Flat B a) : False :=
  absurd ((H triangle (vec [1, 0, 0])).1 triangle_e0_curvature).2 (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|inductive)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class F2WitnessTrichotomyMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        marker = "end WitnessedDifference.F2WitnessTrichotomy"
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: self.original.replace(old, new, 1)
                 for label, (old, new, _decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "F2WitnessTrichotomyMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
