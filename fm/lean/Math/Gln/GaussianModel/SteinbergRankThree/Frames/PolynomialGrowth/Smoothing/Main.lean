import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.Average
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.SmoothMeasure
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.PolynomialCells
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.HolderPowers
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.DirectIntegrals

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Maass Filter Smooth

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} {R : v.Symmetries Φ} {B : Ω.Sub Unit} {ε : ℝ}

theorem Steady.exists_holder (s : R.Steady B) (b : HasBalls G) (p : 0 < ε) : ∃ A, R.Bounded A ∧ dist A B ≤ ε ∧ v.Holder A := by
  have f : v.field B := R.field_le s.mem
  have c := v.act.continuous f
  obtain ⟨𝒦, n, near, k⟩ := local_compact_nhds (x := (1 : G)) (c.tendsto' 1 B (v.act.one_apply f) (Metric.closedBall_mem_nhds B p))
  obtain ⟨μ, C, _, m, l⟩ := b.exists_measure n
  obtain ⟨W, w, o⟩ := Site.exists_large (eventually_on B)
  obtain ⟨u, Z, uniform, q, z, d, i⟩ := IsEnergyMinimisingPair.exists_label R.rich w
  replace o : On Zᶜ B := On.mono o d.subset_compl_right
  have a : Averages u Z (v.act · B) := ⟨uniform, i, c.stronglyMeasurable, fun g => (v.act g).toPPoint.on f o⟩
  have bdd := a.bounded μ z q s k m
  replace q : u.In v.const.toClass := fun V => R.const_le (q V)
  refine ⟨_, bdd, a.dist_const_le μ o (m.mono fun _ m => near m), HolderAlong.holder (C := C) ?_ (R.field_le bdd.mem) fun U t => ?_⟩
  · refine (s.holder.compact f k).imp fun _ h => h.mono fun δ h => ?_
    filter_upwards [h, plateau_ne_zero, plateau_support S.nhd_mem] with α h x y
    exact a.acts_le μ z q (fun g => v.act.mem g f) ⟨y, x⟩ (m.mono h)
  filter_upwards [l U t, self_mem_nhdsWithin] with δ ⟨α, t, area, h⟩ (p : 0 < δ)
  exact ⟨α, t, area, fun g x => le_of_sq_le_sq (by linarith [a.dist_act_sq_le μ q f (h g x)]) p.le⟩

theorem HasDenseSteady.hasGrowth [v.Pointed] (h : R.HasDenseSteady) (b : HasBalls G) : R.HasGrowth := fun {A} a ε p =>
  have ⟨B, s, d⟩ := h a _ (half_pos p)
  have ⟨B', k, e, l⟩ := s.exists_holder b (half_pos p)
  have ⟨C, c⟩ := (bounded_iff_gauge.1 k).2 1
  ⟨B', k, by linarith [dist_triangle_right A B' B], l, l.polynomial (C := C) (by simpa [R.act.one_apply k.mem] using c 0)⟩

end SteinbergRankThree.Surface.Var.Symmetries
