import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Degree
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

namespace SteinbergRankThree.Surface.Var.Stage

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (s : v.Stage) {X : Sys Ω}

theorem variety_isTame : s.variety.IsTame := fun X o δ d => by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 o
  obtain ⟨D, -, near, f⟩ := s.exists_finite a (lt_min p (show 0 < exc N A * δ / 4 by positivity))
  rw [lt_min_iff, dist_eq_excess_add_excess] at near
  replace f := f N n (by linarith [excess_triangle₄ N D A, exc_nonneg A D])
  obtain ⟨C, h⟩ := f.covered _ (half_pos d)
  obtain ⟨j, h⟩ := ((tendsto_add_atTop_nat 1).eventually h).exists
  replace h : s.variety.Narrow _ _ _ := ⟨f.over.pow _, h⟩
  rw [pow_succ'] at h
  refine ⟨_, add_halves δ ▸ (h.of_mul f.over (f.over.pow j)).covers (fun M m Λ l => ?_) o⟩
  have k := div_le_div_of_nonneg_right (Sys.mul_le_add_inf n m.source l A D) m.pos.le
  grw [add_div, ← Sys.excess_mul_hull_mul n m l, ← Sys.excess_mul_hull_mul n m l, ← mul_assoc, mul_div_cancel_right₀ _ m.pos.ne', inf_le_right (a := N)] at k
  refine le_of_mul_le_mul_left ?_ p
  linarith [mul_le_mul_of_nonneg_right (excess_triangle₄ N A D) (Sys.hull_nonneg (X := sys N D * M) (k := s.variety.const) l),
    mul_le_mul_of_nonneg_left ((f.over.top.mul m).hull_le l) (exc_nonneg A D), mul_le_mul_of_nonneg_left near.2.le l,
    show 0 ≤ exc N A * δ * Λ by positivity]

theorem growthLe (x : s.variety.Finite X) {d : ℝ} (l : s.H ⬝ s.variety.cls X ≤ d) : s.variety.GrowthLe X d :=
  x.growthLe s.isSharp s.nef_H s.H_dot_H (fun _ => s.tendsto_pads) l

theorem oftenGrowthLe_iff (x : X.Over v.const s.field) {d : ℝ} :
    s.variety.OftenGrowthLe X d ↔ s.variety.Finite X ∧ s.H ⬝ s.variety.cls X ≤ d :=
  ⟨fun h => ⟨h.finite x, s.degree_le_of_volume fun _ => h.sq_add_le s.isSharp (s.toPolarised_eq ▸ v.isAdditive s.small) s.nef_H s.H_dot_H
    (fun _ => s.tendsto_pads) (fun _ _ _ _ _ => Family.le_hull_mul s.isSharp s.variety_isTame) (h.finite x)⟩, fun h => (s.growthLe h.1 h.2).often⟩

theorem growthLe_iff (x : X.Over v.const s.field) {d : ℝ} : s.variety.GrowthLe X d ↔ s.variety.Finite X ∧ s.H ⬝ s.variety.cls X ≤ d :=
  ⟨fun h => (s.oftenGrowthLe_iff x).1 h.often, fun h => s.growthLe h.1 h.2⟩

theorem frequently_lt_hull (x : s.variety.Finite X) {d K : ℝ} (l : d < s.H ⬝ s.variety.cls X) (k : 1 < K) :
    ∃ᶠ w in atTop, ∀ᶠ p in s.variety.pads w, p.2 * (w ^ 2 + 2 * w * d) < (p.1 * X).hull v.const (p.2 * (K * w ^ 2)) := by
  contrapose! l
  refine ((s.oftenGrowthLe_iff x.over).1 fun ε e => ⟨K, k, ?_⟩).2
  filter_upwards [l, eventually_gt_atTop 0] with w h p
  exact (h.and_eventually (s.variety.pad_over p)).mono fun q ⟨h, _, z⟩ => h.trans (by gcongr; linarith)

end SteinbergRankThree.Surface.Var.Stage
