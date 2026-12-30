import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.HullIntegralCost
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Profile G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}

theorem jetVar_sys (e : S.IsCell E) (a : v.field A) : v.jetVar E (sys N A) = v.acts E (N ⊓ A) A / exc N A := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  rw [jetVar, Sys.rank_sys, s, k, ← v.acts_perm e a g (N ⊓ A)]; simp

theorem truncatedJetRankCost_inf_space_le (e : S.IsCell ψ) (m : T ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T α) (i : Margin α ψ E) (n : v.const N)
    (o : On T.sitesᶜ N) (a : v.dom T A) (b : v.field B) (t : τ ∈ Set.Icc 0 1) :
    v.truncatedJetRankCost ψ τ (N ⊓ T.space) B ≤ τ * (T.unit * E.area * exc N A) + exc (v.jets T α A) B := by
  have h := v.excess_inf_space_jets₂ m f a n o
  have k := v.acts_le_add e b (v.field_jets m f' a) (v.jets T E A) (v.jets T E A)
  rw [(v.vanishes_jets m f f' i a).acts_eq_zero e, excess_self₃] at k
  rw [pow_unit] at h
  grw [truncatedJetRankCost_le e (v.const.inf n (v.const_space m)) b t (v.jets T E A), h, k]; simp

theorem cost_jetHull_bundle_le_area_ratio (e : S.IsCell ψ) (m : T ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T α) (z : α ≠ 0) (i : Margin α ψ E)
    (x : X.Over v.const v.field) (t : τ ∈ Set.Icc 0 1) : v.normalisedTruncatedJetCostRank ψ τ (v.bundle T α X) ≤ τ * (E.area / α.area) := by
  obtain ⟨N, A, R, -, d, oN, oA, rfl⟩ := X.exists_off T.countable
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have o : On T.sitesᶜ N := by sites
  replace a : v.dom T A := v.dom_iff.2 ⟨a, by sites⟩
  have b := v.field_jets m f' a
  have h := v.excess_inf_space_jets₂ m f' a n o
  have := T.unit_pos
  have := Divisor.area_pos.2 z
  rw [pow_unit] at h
  rw [v.bundle_sys m f' o a, normalisedTruncatedJetCostRank_sys e (v.const.inf n (v.const_space m)) b, h]
  grw [truncatedJetRankCost_inf_space_le e m f f' i n o a b t, excess_self₃]
  exact le_of_eq (by field_simp; ring)

theorem normalisedTruncatedJetCostRank_le_jetVar (e : S.IsCell ψ) (s : tsupport E ⊆ S.nhd) (c : S.IsCell α) (i : Margin α ψ E) (x : X.Over v.const v.field)
    (t : τ ∈ Set.Ico 0 1) : v.normalisedTruncatedJetCostRank ψ τ X ≤ τ * (E.area / α.area) + 2 * v.jetVar α X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have b := v.field.inf (v.const_le n) a
  obtain ⟨T, m, f, f', o, d⟩ :=
    (v.fresh_mem.and ((v.fresh_fits s).and ((v.fresh_fits c.small).and ((v.fresh_off N).and (v.fresh_dom b))))).exists
  have r : exc N (N ⊓ A) = exc N A := Hulls.excess_inf_right_of_le₂ le_rfl _
  have pad := v.over_pad m f' c.ne_zero
  have y := (Sys.over_sys.2 ⟨n, b, r ▸ p⟩).mul pad
  have h := normalisedTruncatedJetCostRank_le_of_into e x y (((into_congr (by simp)).trans
    (into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) _ pad)).mono (add_zero 0).le) t
  have k := Sys.rank_mul (sys N (N ⊓ A)) (v.pad T α)
  rw [v.rank_pad f', Sys.rank_sys, r] at k
  rw [Var.pad, sys_mul_of_disjoint disjoint_compl_left o (v.dom_iff.1 d).2 T.on_space (T.on_K ..)] at y h k
  have ⟨n', b', _⟩ := Sys.over_sys.1 y
  have l : exc (v.jets T α (N ⊓ A)) (N ⊓ A ⊔ T.K v.pt α) ≤ 2 * (T.unit * α.area * v.acts α (N ⊓ A) A) := by
    rw [← acts_inf_source c n a inf_le_left, ← v.dist_jets_mark m f' d]
    exact (excess_mono₃ le_rfl (by simp only [Frame.mark, pow_unit]; order)).trans (excess_le_dist₂ ..)
  have := T.unit_pos
  have := c.pos
  rw [normalisedTruncatedJetCostRank_sys e n' b', ← Sys.rank_sys, k] at h
  grw [h, truncatedJetRankCost_inf_space_le e m f f' i n o d b' ⟨t.1, t.2.le⟩, l, r, jetVar_sys c a]
  exact le_of_eq (by field_simp; ring)

theorem cost_area_ratio_le_jetHull_pad (e : S.IsCell ψ) (m : T ∈ v.frames) (c : S.Fits T E) (f : S.Fits T α) (f' : S.Fits T α.star) (z : α ≠ 0)
    (i : Margin α.star E ψ) (t : τ ∈ Set.Ico 0 1) (l : τ * ψ.area ≤ α.area) : τ * (E.area / α.area) ≤ v.normalisedTruncatedJetCostRank ψ τ (v.pad T α) := by
  have n := v.const_space m
  have a := v.field_K m α
  have s := v.shade_le_const e (v.field.inf (v.const_le n) a) n inf_le_left t.2
  have := T.unit_pos
  have := Divisor.area_pos.2 z
  rw [Var.pad, normalisedTruncatedJetCostRank_sys e n a, truncatedJetRankCost_eq e n a t, S.exc_K f, le_div_iff₀ (by positivity)]
  generalize v.shade ψ τ (T.space ⊓ T.K v.pt α) = C at s
  have h := v.le_acts_K (Y := C) e m c f f' i (by rwa [pow_unit])
  simp only [pow_unit] at h
  have k : τ * exc C (T.K v.pt E) ≤ v.acts ψ C (T.K v.pt α) :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right l (exc_nonneg C (T.K v.pt E))]) e.pos
  have := t.1
  grw [← k, ← mul_add, ← excess_triangle₄, S.exc_K c]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Surface.Var
