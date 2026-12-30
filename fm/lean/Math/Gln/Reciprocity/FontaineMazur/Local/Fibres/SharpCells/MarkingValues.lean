import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TamePoints

noncomputable section

open Real RealFiltration FontaineMazurTheory.Registers
open scoped NNReal CatZeroCone

namespace FontaineMazurTheory.Local

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {A α : Type} [Finite A] [Nonempty A] {x y : G.points.Point A}
  {M M' L : ℝ}

structure HasTails (M : ℝ) (x : G.points.Point A) : Prop where
  htLE : HtLE (Point.filt x) 0
  near : ∀ R > (0 : ℝ), ∃ w : RealFiltration G.Sub, w.IsBounded (M * R) ∧ dist (Point.filt x) w ≤ M / R

namespace HasTails

theorem mono (h : HasTails M x) (le : M ≤ M') : HasTails M' x :=
  ⟨h.htLE, fun R hR => (h.near R hR).imp fun _ k => ⟨k.1.mono (by gcongr), k.2.trans (by gcongr)⟩⟩

theorem smul (h : HasTails M x) (c : ℝ≥0) : HasTails (c * M) (c • x) := by
  refine ⟨(h.htLE.smul c).mono (by simp), fun R hR => ?_⟩
  obtain ⟨w, bounded, near⟩ := h.near R hR
  exact ⟨c • w, (bounded.smul c).mono (mul_assoc ..).ge,
    (EuclideanCone.dist_smul_smul c (Point.filt x) w).trans_le (by grw [near, mul_div_assoc])⟩

theorem coneAdd (hx : HasTails M x) (hy : HasTails M' y) : HasTails (M + M') (x ∔ y) := by
  refine ⟨(hx.htLE.coneAdd hy.htLE).mono (by simp), fun R hR => ?_⟩
  obtain ⟨w, bounded, near⟩ := hx.near R hR
  obtain ⟨w', bounded', near'⟩ := hy.near R hR
  refine ⟨w ∔ w', (Boxes.isBounded_coneAdd bounded bounded').mono (add_mul ..).ge, ?_⟩
  change dist (Point.filt x ∔ Point.filt y) _ ≤ _
  grw [EuclideanCone.dist_coneAdd_coneAdd_le, near, near', add_div]

theorem exists_near (h : HasTails M x) (pos : 0 < M) {R : ℝ} (hR : 0 < R) :
    ∃ w, dist (Point.filt x) w ≤ R⁻¹ ∧ w.IsBounded (2 * M ^ 2 * R) ∧ HtLE w 0 := by
  obtain ⟨w, bounded, near⟩ := h.near (2 * M * R) (by positivity)
  obtain ⟨B, e⟩ : ∃ B : ℝ≥0, (B : ℝ) = 2 * M ^ 2 * R := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨_, (Boxes.dist_truncate_le_add _ w B).trans ?_, e ▸ isBounded_truncate _ B, h.htLE.truncate B⟩
  have bounded : w.IsBounded B := bounded.mono (by linarith)
  grw [Pairing.truncate_eq_self bounded, dist_self, near, zero_add]
  field_simp; rfl

theorem isMarkValue (h : HasTails M x) (pos : 0 < M) (le : 2 * M ^ 2 ≤ M') (u₀ : ℝ) : IsMarkValue u₀ M' (Point.filt x) :=
  have : 0 ≤ M' := le_trans (by positivity) le
  ⟨Point.mean_filt x, fun R hR => (h.exists_near pos (by positivity)).imp fun _ k =>
    ⟨k.1, k.2.1.mono (by gcongr), k.2.2.mono (by positivity)⟩⟩

end HasTails

def tailConstant : ℝ := max 1 Boxes.exists_isBounded_near_point.choose

theorem one_le_tailConstant : 1 ≤ tailConstant := le_max_left ..

theorem hasTails_of_eq_point (h : ∃ z, Point.filt x = point z) (pos : 0 < L) (le : ‖x‖ ^ 2 ≤ L ^ 2) :
    HasTails (tailConstant * L) x := by
  obtain ⟨z, e⟩ := h
  obtain ⟨T, near⟩ := Boxes.exists_isBounded_near_point.choose_spec
  replace le : ‖point (G := G) z‖ ^ 2 ≤ L ^ 2 := e ▸ le
  refine ⟨e ▸ htLE_point z, fun R hR => (near z (div_pos pos hR)).imp fun w k => ⟨k.1.mono ?_, ?_⟩⟩
  · grw [e, k.2, ← one_le_tailConstant, one_mul]
  · grw [le, tailConstant, ← le_max_right]; field_simp; rfl

variable (G) (pos : 0 < L) (le : log (Nat.card A) ≤ L ^ 2)
include pos le

theorem hasTails_whole : HasTails (tailConstant * L) (G.points.whole A) :=
  hasTails_of_eq_point ⟨_, rfl⟩ pos (by rwa [G.points.norm_whole_sq])

theorem hasTails_neg : HasTails (tailConstant * L) (G.points.neg A) :=
  hasTails_of_eq_point ⟨_, rfl⟩ pos (by rwa [G.points.norm_neg_sq])

theorem hasTails_info (Z : A → α) : HasTails (tailConstant * L) (G.points.info Z) := by
  by_cases h : Traces.IsUniform Z
  · exact hasTails_of_eq_point (exists_eq_point_of_isMark (G.points.isMark_info h)) pos
      (((G.points.norm_info_sq_le Z).trans (log_le_log (mod_cast Nat.card_pos) (mod_cast Finite.card_range_le Z))).trans le)
  · have := one_le_tailConstant
    rw [Traces.Points.info, dif_neg h, ← EuclideanCone.zero_smul (G.points.neg A)]
    exact ((hasTails_neg G pos le).smul 0).mono (by simp; positivity)

theorem hasTails_infoSubWhole_for_noise (Z : A → α) : HasTails (2 * (tailConstant * L)) (G.points.noise Z) :=
  ((hasTails_info G pos le Z).coneAdd (hasTails_neg G pos le)).mono (two_mul _).ge

end FontaineMazurTheory.Local
