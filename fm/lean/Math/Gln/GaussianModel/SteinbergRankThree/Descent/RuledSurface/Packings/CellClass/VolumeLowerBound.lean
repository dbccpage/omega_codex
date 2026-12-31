import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.BoundedCorankCost
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.BogomolovInequality
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {T : Frame Ω G P} {α : Profile G} {K : Ω.Sub Unit} {c ε W : ℝ}

section
variable (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (k : v.const K) (l : K ≤ T.space) (r : exc K (T.K v.pt α) = T.unit * α.area)
include m f z k l r

theorem finite_generating : v.variety.Finite (sys K (T.K v.pt α)) :=
  (Stage.Fits.finite (s := v.tower) ⟨m, f, Level.bot_fixes, z⟩).sub k l (r ▸ mul_pos T.unit_pos (area_pos.2 z))

theorem cls_generating_le : v.variety.cls (sys K (T.K v.pt α)) ≤ v.variety.cls (v.pad T α) := by
  have := (le_add_of_nonneg_right ((nef_cls _).smul (Sys.rank_nonneg _)).nonneg).trans
    (chern_add_le (Stage.Fits.finite (s := v.tower) ⟨m, f, Level.bot_fixes, z⟩) k l)
  simp only [chern, Sys.rank_sys, r, S.exc_K f] at this
  exact le_of_smul_le_smul_left this (mul_pos T.unit_pos (area_pos.2 z))

theorem degree_generating_le : v.H ⬝ v.variety.cls (sys K (T.K v.pt α)) ≤ T.width + 2 * S.bound * α.peak :=
  (v.tower.nef_H.dot_le (cls_generating_le m f z k l r)).trans (v.tower.degree_le (width_pad m f z Level.bot_fixes))

end

namespace HasProductCorankLeCost
variable (h : v.HasProductCorankLeCost T K c)
include h

theorem finite : ∀ᶠ α in thin G, v.variety.Finite (sys K (T.K v.pt α)) := by
  filter_upwards [S.thin_fits (v.subset h.mem), thin_ne_zero, h.generates] with α f z using finite_generating h.mem f z h.const h.le

theorem le_sqrt (w : T.width ≤ W) (e : 0 < ε) : ∀ᶠ α in thin G, ∀ a, W • v.H + v.variety.cls (sys K (T.K v.pt α)) = a →
    W + T.width - (c + ε) / (W + (W + T.width)) ≤ √(a ⬝ a) := by
  obtain ⟨T', m, rfl, d⟩ := v.exists_frame_off T.countable (T.width_pos.trans_le w)
  filter_upwards [h.finite, h.le_hull m d.symm w e]
  rintro α x l _ rfl
  refine v.tower.isSharp.chord_le x T'.width_pos (le_add_of_nonneg_right T.width_pos.le) (v.tower.tendsto_pads T'.width_pos) fun δ p n => ?_
  obtain ⟨β, l, n⟩ := (l.and (Level.thin_bot (G := G) ▸ v.tower.eventually_pads.1 n T' m rfl)).exists
  simp only [one_div_mul_eq_div, div_div_eq_mul_div, Stage.variety_const] at n
  exact n (by linarith)

omit h [Complete Ω] [IsRich Ω] in
theorem tendsto_loss (c : ℝ) : Tendsto (fun W => c / (W + (W + T.width))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.atTop_add_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))

theorem tendsto_degree : Tendsto (fun α => v.H ⬝ v.variety.cls (sys K (T.K v.pt α))) (thin G) (𝓝 T.width) := by
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · obtain ⟨W, w, small⟩ := ((eventually_ge_atTop T.width).and ((tendsto_loss (T := T) (c + 1)).eventually_lt_const (sub_pos.2 l))).exists
    filter_upwards [h.le_sqrt w one_pos] with α k
    have := v.tower.nef_H.sqrt_mul_le ((v.tower.nef_H.smul (T.width_pos.le.trans w)).add (nef_cls (sys K (T.K v.pt α))))
    rw [dot_add v.H, dot_smul W v.H, Stage.H_dot_H, Real.sqrt_one] at this
    linarith [k _ rfl]
  · filter_upwards [S.thin_fits (v.subset h.mem), thin_ne_zero, h.generates,
      Level.thin_bot (G := G) ▸ (v.tower.tendsto_width _).eventually_lt_const l] with α f z r
    exact (degree_generating_le h.mem f z h.const h.le r).trans_lt

theorem le_volume (e : 0 < ε) : ∀ᶠ α in thin G, T.width ^ 2 - c - ε ≤ v.variety.cls (sys K (T.K v.pt α)) ⬝ v.variety.cls (sys K (T.K v.pt α)) := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨W, w, small⟩ := ((eventually_ge_atTop T.width).and
    (((tendsto_loss (T := T) (c + ε / 3)).const_mul T.width).eventually_lt_const (u := ε / 3) (by rwa [mul_zero]))).exists
  filter_upwards [h.le_sqrt w p, (h.tendsto_degree.const_mul (2 * W)).eventually_lt_const (lt_add_of_pos_right _ p)] with α k d
  have w0 := T.width_pos; have W0 := w0.trans_le w
  have n := (v.tower.nef_H.smul W0.le).add (nef_cls (sys K (T.K v.pt α)))
  have := (mul_le_mul_of_nonneg_left (k _ rfl) (by positivity)).trans (two_mul_le_add_sq (W + T.width) _)
  rw [Real.sq_sqrt (n.dot_nonneg n)] at this
  simp only [add_dot, dot_add, smul_dot, dot_smul, Stage.H_dot_H, dot_comm (v.variety.cls _) v.H] at this
  linarith [div_mul_cancel₀ (c + ε / 3) (by positivity : W + (W + T.width) ≠ 0)]

end HasProductCorankLeCost
end SteinbergRankThree.Surface.Var
