"""Statement mutations of GroupPlaquetteHolonomy that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports SU2Curvature and ChordSquareRepairPrice; LEAN_PATH points at the
library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ProjectionObstruction/Curvature/GroupPlaquetteHolonomy.lean"

MUTATIONS = {
    "M1_corner_commutator_order_swapped": [
        "plaq P (seam P a b) r c = P.op (P.op (P.op b a) (P.inv b)) (P.inv a) := by",
        "plaq P (seam P a b) r c = P.op (P.op (P.op a b) (P.inv a)) (P.inv b) := by"
    ],
    "M2_seam_flat_drops_positive_rows": [
        "theorem seam_flat_iff_commute (hL : 0 < L) (hM : 0 < M) (a b : G) :",
        "theorem seam_flat_iff_commute (hM : 0 < M) (a b : G) :"
    ],
    "M3_rotation_conjugates_by_first_link": [
        "prod P (xs ++ [x]) = P.op (P.op (P.inv x) (prod P (x :: xs))) x := by",
        "prod P (xs ++ [x]) = P.op (P.op x (prod P (x :: xs))) (P.inv x) := by"
    ],
    "M4_reversal_without_inverse": [
        "def revLinks (l : List G) : List G := (l.map P.inv).reverse",
        "def revLinks (l : List G) : List G := l.reverse"
    ],
    "M5_gauge_conjugates_by_wrong_vertex": [
        "plaq P (gaugeConn P g C) r c = P.op (P.op (g r c) (plaq P C r c)) (P.inv (g r c)) := by",
        "plaq P (gaugeConn P g C) r c = P.op (P.op (g r (nxt c)) (plaq P C r c)) (P.inv (g r (nxt c))) := by"
    ],
    "M6_s3_flat_census_19": [
        "((pairs 6).filter (seamFlat34 s3)).length = 18 := by decide",
        "((pairs 6).filter (seamFlat34 s3)).length = 19 := by decide"
    ],
    "M7_q8_flat_census_42": [
        "((pairs 8).filter (seamFlat34 q8)).length = 40 := by decide",
        "((pairs 8).filter (seamFlat34 q8)).length = 42 := by decide"
    ],
    "M8_q8_table_entry_flipped": [
        "[2, 3, 1, 0, 6, 7, 5, 4],",
        "[2, 3, 1, 0, 7, 6, 5, 4],"
    ],
    "M9_s3_table_entry_flipped": [
        "[3, 5, 4, 0, 2, 1]",
        "[3, 4, 5, 0, 2, 1]"
    ],
    "M10_gauge_trivial_only_a": [
        "GaugeTrivial P (seam (L := L) (M := M) P a b) ↔ a = P.e ∧ b = P.e := by",
        "GaugeTrivial P (seam (L := L) (M := M) P a b) ↔ a = P.e := by"
    ],
    "M11_readout_drops_commutativity": [
        "theorem abelian_readout_blind_seam {L M : Nat} (φ : Hom P Q)\n    (hc : ∀ x y : K, Q.op x y = Q.op y x) (a b : G)",
        "theorem abelian_readout_blind_seam {L M : Nat} (φ : Hom P Q)\n    (a b : G)"
    ],
    "M12_sign_marks_a_three_cycle_odd": [
        "f a := decide (3 ≤ a.val)",
        "f a := decide (2 ≤ a.val)"
    ],
    "M13_reversed_word_is_identity": [
        "prod s3 [3, 1, 0, 5].reverse = 1 := by decide",
        "prod s3 [3, 1, 0, 5].reverse = 0 := by decide"
    ],
    "M14_base02_link_flipped": [
        "[[0, 3, 0, 1, 2], [2, 4, 1, 3, 5]",
        "[[0, 3, 0, 1, 2], [2, 4, 1, 3, 4]"
    ],
    "M15_base02_nonidentity_count_31": [
        ").countP (fun x => x != 0) = 28 := by",
        ").countP (fun x => x != 0) = 31 := by"
    ],
    "M16_reverse_drops_antisymmetry": [
        "theorem pathHol_reverse (U : V → V → G) (hU : ∀ u v, U v u = P.inv (U u v)) :",
        "theorem pathHol_reverse (U : V → V → G) :"
    ],
    "M17_closed_gauge_drops_closedness": [
        "theorem closed_gauge_conj (g : V → G) (U : V → V → G) (v : V) (vs : List V)\n    (hc : lastV v vs = v) :",
        "theorem closed_gauge_conj (g : V → G) (U : V → V → G) (v : V) (vs : List V) :"
    ],
    "M18_seam_cycle_A_is_b": [
        "cycA P hL hM (seam (L := L) (M := M) P a b) = a :=",
        "cycA P hL hM (seam (L := L) (M := M) P a b) = b :="
    ],
    "M19_q8_two_involutions": [
        "(q8.op x x = 0 ∧ x ≠ 0) ↔ x = 1 := by decide",
        "(q8.op x x = 0 ∧ x ≠ 0) ↔ x = 2 := by decide"
    ],
    "M20_pois09_link_moved_to_boundary": [
        "H r c := if r.val = 1 ∧ c.val = 1 then 1 else 0",
        "H r c := if r.val = 1 ∧ c.val = 2 then 1 else 0"
    ],
    "M21_other_plaquettes_drop_off_corner": [
        "theorem seam_other_flat (a b : G) (r : Fin L) (c : Fin M)\n    (hrc : r.val + 1 ≠ L ∨ c.val + 1 ≠ M) :",
        "theorem seam_other_flat (a b : G) (r : Fin L) (c : Fin M) :"
    ],
    "M22_skip_verdict_drops_negation": [
        "(∀ r c, ¬ (∀ x ∈ plaqLinks P C r c, x = P.e) → plaq P C r c = P.e) := by",
        "(∀ r c, (∀ x ∈ plaqLinks P C r c, x = P.e) → plaq P C r c = P.e) := by"
    ],
    "M23_path_gauge_first_vertex_at_end": [
        "P.op (P.op (g v) (pathHol P U (v :: vs))) (P.inv (g (lastV v vs))) := by",
        "P.op (P.op (g v) (pathHol P U (v :: vs))) (P.inv (g v)) := by"
    ],
    "M24_gauge_flat_iff_trivial_links": [
        "(∀ r c, plaq P (gaugeConn P g C) r c = P.e) ↔ (∀ r c, plaq P C r c = P.e) := by",
        "(∀ r c, plaq P (gaugeConn P g C) r c = P.e) ↔ (∀ r c, C.H r c = P.e) := by"
    ],
    "M25_cycA_gauge_wrong_vertex": [
        "P.op (P.op (g ⟨0, hL⟩ ⟨0, hM⟩) (cycA P hL hM C)) (P.inv (g ⟨0, hL⟩ ⟨0, hM⟩)) := by",
        "P.op (P.op (g ⟨0, hL⟩ (finMod hM 1)) (cycA P hL hM C)) (P.inv (g ⟨0, hL⟩ (finMod hM 1))) := by"
    ],
    "M26_cycB_gauge_wrong_vertex": [
        "P.op (P.op (g ⟨0, hL⟩ ⟨0, hM⟩) (cycB P hL hM C)) (P.inv (g ⟨0, hL⟩ ⟨0, hM⟩)) := by",
        "P.op (P.op (g (finMod hL 1) ⟨0, hM⟩) (cycB P hL hM C)) (P.inv (g (finMod hL 1) ⟨0, hM⟩)) := by"
    ],
    "M27_base02_every_link_nonidentity": [
        "theorem base02_no_skippable : ∀ r c, ∃ x ∈ openLinks s3 base02 r c, x ≠ 0 := by decide",
        "theorem base02_no_skippable : ∀ r c, ∀ x ∈ openLinks s3 base02 r c, x ≠ 0 := by decide"
    ],
    "M28_pois09_three_nonflat": [
        ").countP (fun x => x != 0) = 2 := by",
        ").countP (fun x => x != 0) = 3 := by"
    ],
    "M29_q8_seam_trivial_only_a": [
        "GaugeTrivial q8 (seam (L := 3) (M := 4) q8 a b) ↔ a = 0 ∧ b = 0 :=",
        "GaugeTrivial q8 (seam (L := 3) (M := 4) q8 a b) ↔ a = 0 :="
    ],
    "M30_not_decides_drops_commutativity": [
        "theorem abelian_readout_not_decides_s3 {K : Type} {Q : Grp K} (φ : Hom s3 Q)\n    (hc : ∀ x y : K, Q.op x y = Q.op y x) :",
        "theorem abelian_readout_not_decides_s3 {K : Type} {Q : Grp K} (φ : Hom s3 Q) :"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class GroupPlaquetteHolonomyMutationTests(unittest.TestCase):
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
            path = tmp / "GroupPlaquetteHolonomyMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
