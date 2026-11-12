"""Statement mutations of RationalGleasonCountermodels that must be false.

Each mutation changes a theorem statement, a hypothesis, a fixture or a definition so that
the statement becomes false. Gated like the other real-Lean mutation tests. The module
imports CabelloParity and FiniteHermitianization; the check file is compiled with
`lake env lean`, so the module itself need not be a build root.

Every mutation names its declaration and how its falsity is shown:
* "decide": the mutated declaration is a closed finite statement. Its mutated text is
  appended to the module as an `example` with the same proof; the kernel must evaluate it
  to false, with exactly one `decide` failure inside that example.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with an explicit counterexample (a frame of integer rays, a zero vector, a zero form,
  the residual `s3`). For the definition mutant (pairSign read modulo 2) the refutation
  states the mutated frame law of the sign on the rays it reads.
All refutations and all decide examples go into one copy of the module, compiled once:
the only errors allowed are the decide failures, one per decide example, and no `sorry`.
"""
from __future__ import annotations

import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RationalGleasonCountermodels.lean"
MARKER = "end WitnessedDifference.RationalGleasonCountermodels"

SGN_HEAD = (
    "theorem sgn_frame_sum {u v w : Vec3} (hu : IsRay u) (hv : IsRay v) (hw : IsRay w)\n"
    "    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0) :\n"
    "    sgn u + sgn v + sgn w = 0 := by")

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_binary_frame_drops_nonzero": (
        "theorem binary_frame {u v : Vec2} (hu : u.NonZero) (hv : v.NonZero)",
        "theorem binary_frame {u v : Vec2} (hu : u.NonZero)",
        "binary_frame", "refute"),
    "M2_parity_frame_sum_two": (
        "    parity u + parity v + parity w = 1 := by",
        "    parity u + parity v + parity w = 2 := by",
        "parity_frame", "refute"),
    "M3_parity_sixth_ray_consistent": (
        "    ∀ v ∈ [(⟨1, 0, 0⟩ : Vec3), ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨3, 4, 0⟩, ⟨0, 3, 4⟩],",
        "    ∀ v ∈ [(⟨1, 0, 0⟩ : Vec3), ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨3, 4, 0⟩, ⟨0, 3, 4⟩, ⟨0, 4, 3⟩],",
        "parity_five_ray_form", "decide"),
    "M4_sgn_frame_drops_orthogonality": (
        SGN_HEAD,
        SGN_HEAD.replace("(huv : u.dot v = 0) ", ""),
        "sgn_frame_sum", "refute"),
    "M5_exotic_frame_total_four": (
        "    exotic3 u + exotic3 v + exotic3 w = 3 := by",
        "    exotic3 u + exotic3 v + exotic3 w = 4 := by",
        "exotic_frame", "refute"),
    "M6_kernel_defect_five": (
        "(exotic3 ⟨1, 1, 0⟩ * 2 + exotic3 ⟨1, 0, 1⟩ * 2 + exotic3 ⟨0, 1, 1⟩ * 2) = 6 := by decide",
        "(exotic3 ⟨1, 1, 0⟩ * 2 + exotic3 ⟨1, 0, 1⟩ * 2 + exotic3 ⟨0, 1, 1⟩ * 2) = 5 := by decide",
        "exotic_kernel_defect", "decide"),
    "M7_s3_frame_total_one": (
        "theorem s3_frame {u v w : Vec3} (h : IsFrame u v w) : s3 u + s3 v + s3 w = 0 := by",
        "theorem s3_frame {u v w : Vec3} (h : IsFrame u v w) : s3 u + s3 v + s3 w = 1 := by",
        "s3_frame", "refute"),
    "M8_s3_unit_class_flipped": (
        "s3 ⟨1, 1, 1⟩ = 1 ∧ s3 ⟨1, -1, 0⟩ = 0 ∧",
        "s3 ⟨1, 1, 1⟩ = -1 ∧ s3 ⟨1, -1, 0⟩ = 0 ∧",
        "s3_fixtures", "decide"),
    "M9_oscillation_wrong_residue": (
        "s3 ⟨9 * m + 1, 1, 1⟩ = 1 ∧ s3 ⟨9 * m + 7, 1, 1⟩ = -1 ∧",
        "s3 ⟨9 * m + 1, 1, 1⟩ = 1 ∧ s3 ⟨9 * m + 4, 1, 1⟩ = -1 ∧",
        "s3_oscillates_near_e1", "refute"),
    "M10_one_sided_drops_sign": (
        "    (hle : ∀ v, v ≠ Vec3.zero → q v ≤ f v) {v : Vec3} (hv : v ≠ Vec3.zero) : f v = q v := by",
        "    {v : Vec3} (hv : v ≠ Vec3.zero) : f v = q v := by",
        "one_sided_residual", "refute"),
    "M11_cabello_witness_nonneg": (
        "    gapForm ⟨2, 1, 0, 0⟩ = -2 := by decide",
        "    0 ≤ gapForm ⟨2, 1, 0, 0⟩ := by decide",
        "cabello_positivity_gap", "decide"),
    "M12_peres_basis_sum": (
        "    peresBases.all (fun b => basisGapSum b == 16) := by decide",
        "    peresBases.all (fun b => basisGapSum b == 15) := by decide",
        "peres_positivity_gap", "decide"),
    "M13_exotic_not_quadratic_drops_nonzero_scale": (
        "    ¬ ∃ (n : Int) (r : Sym3), n ≠ 0 ∧ ∀ v : Vec3, IsRay v →",
        "    ¬ ∃ (n : Int) (r : Sym3), ∀ v : Vec3, IsRay v →",
        "exotic_not_quadratic", "refute"),
    "M14_sgn_frame_drops_ray_hypothesis": (
        SGN_HEAD,
        SGN_HEAD.replace("(hu : IsRay u) ", ""),
        "sgn_frame_sum", "refute"),
    "M15_sphere_lemma_drops_odd_clause": (
        "theorem sphere_ray_one_odd {v : Vec3} (hv : IsSphereRay v) :",
        "theorem sphere_ray_one_odd {v : Vec3} (hv : ∃ n : Int, v.normSq = n * n) :",
        "sphere_ray_one_odd", "refute"),
    "M16_s3_smul_drops_nonzero_scale": (
        "theorem s3_smul {m : Int} (hm : m ≠ 0) (v : Vec3) : s3 (smul m v) = s3 v := by",
        "theorem s3_smul {m : Int} (v : Vec3) : s3 (smul m v) = s3 v := by",
        "s3_smul", "refute"),
    "M17_herm_tomography_eight_rays": (
        "theorem herm_tomography_unique (h k : Herm3) (hag : ∀ v ∈ nineRays, h.eval v = k.eval v) :",
        "theorem herm_tomography_unique (h k : Herm3) (hag : ∀ v ∈ nineRays.dropLast, h.eval v = k.eval v) :",
        "herm_tomography_unique", "refute"),
    "M18_sym_tomography_drops_sixth_ray": (
        "    (h5 : r.eval ⟨1, 0, 1⟩ = s.eval ⟨1, 0, 1⟩) (h6 : r.eval ⟨0, 1, 1⟩ = s.eval ⟨0, 1, 1⟩) :",
        "    (h5 : r.eval ⟨1, 0, 1⟩ = s.eval ⟨1, 0, 1⟩) :",
        "sym_tomography_unique", "refute"),
    "M19_axis2_frame_drops_nonzero": (
        "theorem axis2_frame {u v : GVec2} (hu : u.NonZero) (hv : v.NonZero) (h : u.Orth v) :",
        "theorem axis2_frame {u v : GVec2} (hu : u.NonZero) (h : u.Orth v) :",
        "axis2_frame", "refute"),
    "M20_axis2_not_quadratic_drops_nonzero_scale": (
        "    ¬ ∃ n d1 d2 ar ai : Int, n ≠ 0 ∧ ∀ v : GVec2, v.NonZero →",
        "    ¬ ∃ n d1 d2 ar ai : Int, ∀ v : GVec2, v.NonZero →",
        "axis2_not_quadratic", "refute"),
    "M21_binary_not_quadratic_drops_nonzero_scale": (
        "    ¬ ∃ n a b c : Int, n ≠ 0 ∧ ∀ v : Vec2, v.NonZero →",
        "    ¬ ∃ n a b c : Int, ∀ v : Vec2, v.NonZero →",
        "binary_not_quadratic", "refute"),
    "M22_kernel_relation_drops_e3": (
        "    r.eval ⟨1, 1, 1⟩ + r.eval ⟨1, 0, 0⟩ + r.eval ⟨0, 1, 0⟩ + r.eval ⟨0, 0, 1⟩ =",
        "    r.eval ⟨1, 1, 1⟩ + r.eval ⟨1, 0, 0⟩ + r.eval ⟨0, 1, 0⟩ =",
        "kernel_relation", "refute"),
    "M23_vanishing_drops_sign": (
        "    (hn : ∀ v, v ≠ Vec3.zero → 0 ≤ g v) {v : Vec3} (hv : v ≠ Vec3.zero) : g v = 0 := by",
        "    {v : Vec3} (hv : v ≠ Vec3.zero) : g v = 0 := by",
        "zero_weight_nonneg_vanishes", "refute"),
    "M24_frame_norm_product_drops_orthogonality": (
        "theorem frame_norm_product {u v w : Vec3} (huv : u.dot v = 0) (huw : u.dot w = 0)\n    (hvw : v.dot w = 0) :",
        "theorem frame_norm_product {u v w : Vec3} (huv : u.dot v = 0) (huw : u.dot w = 0) :",
        "frame_norm_product", "refute"),
    "M25_pair_identity_drops_orthogonality": (
        "theorem orth_pair_identity {u v : Vec3} (h : u.dot v = 0) :",
        "theorem orth_pair_identity {u v : Vec3} :",
        "orth_pair_identity", "refute"),
    "M26_pair_sign_modulo_two": (
        "def pairSign (x y : Int) : Int := if (x - y) % 4 = 0 then -1 else 1",
        "def pairSign (x y : Int) : Int := if (x - y) % 2 = 0 then -1 else 1",
        "pairSign_cancel", "refute"),
    "M27_one_sided_drops_frame_law_of_f": (
        "    (hf : ∀ u v w, IsFrame u v w → f u + f v + f w = c)\n    (hq : ∀ u v w, IsFrame u v w → q u + q v + q w = c)\n    (hle",
        "    (hq : ∀ u v w, IsFrame u v w → q u + q v + q w = c)\n    (hle",
        "one_sided_residual", "refute"),
}
REFUTATIONS = {
    "M1_binary_frame_drops_nonzero": """
example (H : ∀ {u v : Vec2} (hu : u.NonZero) (h : u.x * v.x + u.y * v.y = 0),
    binary u + binary v = 1) : False := by
  have := H (u := ⟨1, 0⟩) (v := ⟨0, 0⟩) (by unfold Vec2.NonZero; decide) (by decide)
  exact absurd this (by decide)
""",
    "M2_parity_frame_sum_two": """
example (H : ∀ {u v w : Vec3} (hu : IsSphereRay u) (hv : IsSphereRay v)
    (hw : IsSphereRay w) (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0),
    parity u + parity v + parity w = 2) : False := by
  obtain ⟨r1, r2, r3, d1, d2, d3, _⟩ := sphere_frame_fixture
  exact absurd (H r1 r2 r3 d1 d2 d3) (by decide)
""",
    "M4_sgn_frame_drops_orthogonality": """
example (H : ∀ {u v w : Vec3} (hu : IsRay u) (hv : IsRay v) (hw : IsRay w)
    (huw : u.dot w = 0) (hvw : v.dot w = 0), sgn u + sgn v + sgn w = 0) : False := by
  have := H (u := ⟨1, 1, 0⟩) (v := ⟨1, 1, 0⟩) (w := ⟨0, 0, 1⟩)
    (by unfold IsRay; decide) (by unfold IsRay; decide) (by unfold IsRay; decide)
    (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M5_exotic_frame_total_four": """
example (H : ∀ {u v w : Vec3} (hu : IsRay u) (hv : IsRay v) (hw : IsRay w)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0),
    exotic3 u + exotic3 v + exotic3 w = 4) : False := by
  have := H (u := ⟨1, 0, 0⟩) (v := ⟨0, 1, 0⟩) (w := ⟨0, 0, 1⟩)
    (by unfold IsRay; decide) (by unfold IsRay; decide) (by unfold IsRay; decide)
    (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M7_s3_frame_total_one": """
example (H : ∀ {u v w : Vec3} (h : IsFrame u v w), s3 u + s3 v + s3 w = 1) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hf⟩ := s3_fixtures
  exact absurd (H hf) (by decide)
""",
    "M9_oscillation_wrong_residue": """
example (H : ∀ (m : Nat),
    s3 ⟨9 * m + 1, 1, 1⟩ = 1 ∧ s3 ⟨9 * m + 4, 1, 1⟩ = -1 ∧ s3 ⟨1, 0, 0⟩ = 0) : False := by
  have := (H 0).2.1
  exact absurd this (by decide)
""",
    "M10_one_sided_drops_sign": """
example (H : ∀ (f q : Vec3 → Q) (c : Q)
    (hf : ∀ u v w, IsFrame u v w → f u + f v + f w = c)
    (hq : ∀ u v w, IsFrame u v w → q u + q v + q w = c)
    {v : Vec3} (hv : v ≠ Vec3.zero), f v = q v) : False := by
  obtain ⟨g, hg, h1⟩ := zero_weight_sign_needed
  have := H g (fun _ => 0) 0 hg
    (fun _ _ _ _ => by
      rw [FiniteHermitianization.Q.add_zero, FiniteHermitianization.Q.add_zero])
    (v := ⟨1, 1, 1⟩) (by decide)
  exact h1 this
""",
    "M13_exotic_not_quadratic_drops_nonzero_scale": """
example (H : ¬ ∃ (n : Int) (r : Sym3), ∀ v : Vec3, IsRay v →
      3 * r.eval v = n * exotic3 v * v.normSq) : False :=
  H ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, fun v _ => by simp [Sym3.eval]⟩
""",
    "M14_sgn_frame_drops_ray_hypothesis": """
example (H : ∀ {u v w : Vec3} (hv : IsRay v) (hw : IsRay w)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0),
    sgn u + sgn v + sgn w = 0) : False := by
  have := H (u := ⟨2, -2, -4⟩) (v := ⟨1, 1, 0⟩) (w := ⟨1, -1, 1⟩)
    (by unfold IsRay; decide) (by unfold IsRay; decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M15_sphere_lemma_drops_odd_clause": """
example (H : ∀ {v : Vec3}, (∃ n : Int, v.normSq = n * n) →
    (v.a % 2 = 1 ∧ v.b % 2 = 0 ∧ v.c % 2 = 0) ∨ (v.a % 2 = 0 ∧ v.b % 2 = 1 ∧ v.c % 2 = 0) ∨
      (v.a % 2 = 0 ∧ v.b % 2 = 0 ∧ v.c % 2 = 1)) : False := by
  have := H (v := ⟨0, 0, 2⟩) ⟨2, by decide⟩
  exact absurd this (by decide)
""",
    "M16_s3_smul_drops_nonzero_scale": """
example (H : ∀ {m : Int} (v : Vec3), s3 (smul m v) = s3 v) : False := by
  have := H (m := 0) ⟨1, 1, 1⟩
  exact absurd this (by decide)
""",
    "M17_herm_tomography_eight_rays": """
example (H : ∀ (h k : Herm3), (∀ v ∈ nineRays.dropLast, h.eval v = k.eval v) → h = k) :
    False := by
  have := H ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩ (by decide)
  exact absurd this (by decide)
""",
    "M18_sym_tomography_drops_sixth_ray": """
example (H : ∀ (r s : Sym3)
    (h1 : r.eval ⟨1, 0, 0⟩ = s.eval ⟨1, 0, 0⟩) (h2 : r.eval ⟨0, 1, 0⟩ = s.eval ⟨0, 1, 0⟩)
    (h3 : r.eval ⟨0, 0, 1⟩ = s.eval ⟨0, 0, 1⟩) (h4 : r.eval ⟨1, 1, 0⟩ = s.eval ⟨1, 1, 0⟩)
    (h5 : r.eval ⟨1, 0, 1⟩ = s.eval ⟨1, 0, 1⟩), r = s) : False := by
  have := H ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M19_axis2_frame_drops_nonzero": """
example (H : ∀ {u v : GVec2} (hu : u.NonZero) (h : u.Orth v), axis2 u + axis2 v = 2) :
    False := by
  have := H (u := ⟨1, 0, 0, 0⟩) (v := ⟨0, 0, 0, 0⟩) (by unfold GVec2.NonZero; decide)
    (by unfold GVec2.Orth; decide)
  exact absurd this (by decide)
""",
    "M20_axis2_not_quadratic_drops_nonzero_scale": """
example (H : ¬ ∃ n d1 d2 ar ai : Int, ∀ v : GVec2, v.NonZero →
      2 * (d1 * (v.xr * v.xr + v.xi * v.xi) + d2 * (v.yr * v.yr + v.yi * v.yi) +
        2 * (ar * gConjMulRe v.xr v.xi v.yr v.yi - ai * gConjMulIm v.xr v.xi v.yr v.yi)) =
        n * axis2 v * (v.xr * v.xr + v.xi * v.xi + v.yr * v.yr + v.yi * v.yi)) : False :=
  H ⟨0, 0, 0, 0, 0, fun v _ => by simp⟩
""",
    "M21_binary_not_quadratic_drops_nonzero_scale": """
example (H : ¬ ∃ n a b c : Int, ∀ v : Vec2, v.NonZero →
      a * (v.x * v.x) + 2 * b * (v.x * v.y) + c * (v.y * v.y) =
        n * binary v * (v.x * v.x + v.y * v.y)) : False :=
  H ⟨0, 0, 0, 0, fun v _ => by simp⟩
""",
    "M22_kernel_relation_drops_e3": """
example (H : ∀ r : Sym3, r.eval ⟨1, 1, 1⟩ + r.eval ⟨1, 0, 0⟩ + r.eval ⟨0, 1, 0⟩ =
      r.eval ⟨1, 1, 0⟩ + r.eval ⟨1, 0, 1⟩ + r.eval ⟨0, 1, 1⟩) : False := by
  have := H ⟨0, 0, 1, 0, 0, 0⟩
  exact absurd this (by decide)
""",
    "M23_vanishing_drops_sign": """
example (H : ∀ (g : Vec3 → Q) (hz : ∀ u v w, IsFrame u v w → g u + g v + g w = 0)
    {v : Vec3} (hv : v ≠ Vec3.zero), g v = 0) : False := by
  obtain ⟨g, hg, h1⟩ := zero_weight_sign_needed
  exact h1 (H g hg (v := ⟨1, 1, 1⟩) (by decide))
""",
    "M24_frame_norm_product_drops_orthogonality": """
example (H : ∀ {u v w : Vec3} (huv : u.dot v = 0) (huw : u.dot w = 0),
    u.normSq * v.normSq * w.normSq = (cross u v).dot w * (cross u v).dot w) : False := by
  have := H (u := ⟨1, 0, 0⟩) (v := ⟨0, 1, 0⟩) (w := ⟨0, 1, 1⟩) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M25_pair_identity_drops_orthogonality": """
example (H : ∀ {u v : Vec3}, u.normSq * v.normSq =
      (cross u v).a * (cross u v).a + v.a * v.a * u.normSq + u.a * u.a * v.normSq) : False := by
  have := H (u := ⟨1, 0, 0⟩) (v := ⟨1, 0, 0⟩)
  exact absurd this (by decide)
""",
    "M26_pair_sign_modulo_two": """
def pairSign2 (x y : Int) : Int := if (x - y) % 2 = 0 then -1 else 1

def sgn2 (v : Vec3) : Int :=
  if v.a % 2 = 1 ∧ v.b % 2 = 1 ∧ v.c % 2 = 0 then pairSign2 v.a v.b
  else if v.a % 2 = 1 ∧ v.b % 2 = 0 ∧ v.c % 2 = 1 then pairSign2 v.a v.c
  else if v.a % 2 = 0 ∧ v.b % 2 = 1 ∧ v.c % 2 = 1 then pairSign2 v.b v.c
  else 0

example (H : ∀ {u v w : Vec3} (hu : IsRay u) (hv : IsRay v) (hw : IsRay w)
    (huv : u.dot v = 0) (huw : u.dot w = 0) (hvw : v.dot w = 0),
    sgn2 u + sgn2 v + sgn2 w = 0) : False := by
  have := H (u := ⟨1, 1, 0⟩) (v := ⟨1, -1, 0⟩) (w := ⟨0, 0, 1⟩)
    (by unfold IsRay; decide) (by unfold IsRay; decide) (by unfold IsRay; decide)
    (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M27_one_sided_drops_frame_law_of_f": """
example (H : ∀ (f q : Vec3 → Q) (c : Q)
    (hq : ∀ u v w, IsFrame u v w → q u + q v + q w = c)
    (hle : ∀ v, v ≠ Vec3.zero → q v ≤ f v) {v : Vec3} (hv : v ≠ Vec3.zero), f v = q v) :
    False := by
  have := H (fun _ => 1) (fun _ => 0) 0
    (fun _ _ _ _ => by
      rw [FiniteHermitianization.Q.add_zero, FiniteHermitianization.Q.add_zero])
    (fun _ _ => by decide) (v := ⟨1, 0, 0⟩) (by decide)
  exact absurd this (by decide)
""",
}

# A definition mutant is tied through a theorem that reads the definition: the refutation
# carries verbatim copies of the mutated definitions under new names, and its H must be that
# theorem's statement with the names replaced.
DEFINITION_TIES = {
    "M26_pair_sign_modulo_two": ("sgn_frame_sum", ("pairSign", "sgn"),
                                 {"pairSign": "pairSign2", "sgn": "sgn2"}),
}

ERROR_LINE = re.compile(r":(\d+):\d+: error")
DECIDE_FALSE = "`decide` proved that the proposition"


def declaration_block(text, decl):
    """The text of `theorem decl` up to the next blank line."""
    start = text.index(f"\ntheorem {decl} ") + 1
    end = text.find("\n\n", start)
    return text[start:end if end >= 0 else len(text)]


def rename(text, names):
    for old, new in names.items():
        text = re.sub(rf"\b{old}\b", new, text)
    return text


def def_block(text, name):
    start = text.index(f"\ndef {name} ") + 1
    end = text.find("\n\n", start)
    return text[start:end]


def split_refutation(ref):
    """(text before the example, H's statement, proof after `:=`)."""
    m = re.search(r"example \(H : (.*?)\) :\s*False :=(.*)", ref, re.S)
    return ref[:m.start()], m.group(1), m.group(2).strip()


def errors(output):
    return [(int(m.group(1)), line) for line in output.splitlines()
            for m in [ERROR_LINE.search(line)] if m]


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RationalGleasonCountermodelsMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_table_shape(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (old, new, decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)
            self.assertNotEqual(old, new, label)
            self.assertEqual(self.original.count(old), 1, label)
            if kind == "decide":
                self.assertIn(old, declaration_block(self.original, decl), label)

    def test_refutations_and_decide_mutants(self):
        self.assertEqual(self.original.count(MARKER), 1)
        pieces, spans = [], {}
        body = self.original[:self.original.index(MARKER)]
        line = body.count("\n") + 1
        for text in REFUTATIONS.values():
            pieces.append(text.strip() + "\n")
        refut = "\n".join(pieces) + "\n"
        line += refut.count("\n")
        decide_text = ""
        for label, (old, new, decl, kind) in MUTATIONS.items():
            if kind != "decide":
                continue
            block = declaration_block(self.original, decl).replace(old, new, 1)
            example = re.sub(r"^theorem \S+", "example", block, count=1) + "\n\n"
            first = line + decide_text.count("\n")
            spans[label] = (first, first + example.count("\n") - 1)
            decide_text += example
        result = self._compile(body + refut + decide_text + MARKER + "\n")
        output = result.stdout + result.stderr
        self.assertNotIn("sorry", output)
        found = errors(output)
        self.assertEqual(len(found), len(spans), output)
        for label, (lo, hi) in spans.items():
            with self.subTest(label=label):
                hits = [l for n, l in found if lo <= n <= hi]
                self.assertEqual(len(hits), 1, (label, lo, hi, output))
                self.assertIn(DECIDE_FALSE, hits[0], label)

    def test_definition_copies_are_verbatim(self):
        for label, (_decl, defs, names) in DEFINITION_TIES.items():
            old, new, _d, _k = MUTATIONS[label]
            mutated = self.original.replace(old, new, 1)
            prefix, _t, _p = split_refutation(REFUTATIONS[label])
            for name in defs:
                self.assertIn(rename(def_block(mutated, name), names), prefix, (label, name))

    def test_refutations_refute_the_mutated_statements(self):
        """Each refute mutant's statement, rebuilt from its edit and stubbed, must have the
        type of the refutation's H."""
        stubs, extra = [], []
        for label, (old, new, decl, kind) in MUTATIONS.items():
            if kind != "refute":
                continue
            prefix, statement, proof = split_refutation(REFUTATIONS[label].strip())
            text = self.original.replace(old, new, 1)
            names = {}
            if label in DEFINITION_TIES:
                decl, _defs, names = DEFINITION_TIES[label]
                extra.append(prefix)
            block = declaration_block(text, decl)
            sig = rename(block[:block.index(":= by")], names)
            stub = f"{decl}_mut_{label.split('_')[0]}"
            sig = sig.replace(f"theorem {decl} ", f"theorem {stub} ", 1)
            body = proof[2:] if proof.startswith("by") else f"\n  exact {proof}"
            stubs.append(f"{sig}:= sorry\n\nexample : False := by\n"
                         f"  have H : {statement} := @{stub}\n{body}\n")
        body = self.original[:self.original.index(MARKER)]
        result = self._compile(body + "\n".join(extra) + "\n" + "\n".join(stubs) + "\n" + MARKER + "\n")
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertEqual(errors(output), [], output)
        self.assertEqual(output.count("declaration uses `sorry`") + output.count("declaration uses 'sorry'"),
                         len(stubs), output)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "RationalGleasonCountermodelsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
