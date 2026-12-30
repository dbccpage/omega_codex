import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Entropy.HullIntegralCost
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.JetBundle

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Cell G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}

theorem jetVar_sys (e : S.IsCell E) (a : v.field A) : v.jetVar E (sys N A) = v.acts E (N ⊓ A) A / exc N A := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  rw [jetVar, Sys.rank_sys, s, k, ← v.acts_perm e a g (N ⊓ A)]; simp

theorem minExcessBelowCost_frame_le (e : S.IsCell ψ) (m : T ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T α) (i : Margin α ψ E) (n : v.const N)
    (o : On T.sitesᶜ N) (a : v.dom T A) (b : v.field B) (t : τ ∈ Set.Icc 0 1) :
    v.minExcessBelowCost ψ τ (N ⊓ T.space) B ≤ τ * (T.unit * E.area * exc N A) + exc (v.jets T α A) B := by
  have h := v.exc_inf_space_pow_jets_eq m f a n o
  have k := v.acts_le_add e b (v.field_jets m f' a) (v.jets T E A) (v.jets T E A)
  rw [(v.vanishes_jets m f f' i a).acts_eq_zero e, excess_self₃] at k
  rw [pow_unit] at h
  grw [minExcessBelowCost_le e (v.const.inf n (v.const_space m)) b t (v.jets T E A), h, k]; simp

theorem jetCostShareBelow_le_jetVar (e : S.IsCell ψ) (s : E.supp ⊆ S.nhd) (c : S.IsCell α) (i : Margin α ψ E) (x : X.Over v.const v.field)
    (t : τ ∈ Set.Ico 0 1) : v.jetCostShareBelow ψ τ X ≤ τ * (E.area / α.area) + 2 * v.jetVar α X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have b := v.field.inf (v.const_le n) a
  obtain ⟨T, m, f, f', o, d⟩ :=
    (v.fresh_mem.and ((v.fresh_fits s).and ((v.fresh_fits c.small).and ((v.fresh_off N).and (v.fresh_dom b))))).exists
  have r : exc N (N ⊓ A) = exc N A := Hulls.excess_inf_right_of_le₂ le_rfl _
  have pad := v.over_pad m f' c.ne_zero
  have y := (Sys.over_sys.2 ⟨n, b, r ▸ p⟩).mul pad
  have h := jetCostShareBelow_le_of_into e x y (((into_congr (by simp)).trans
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
  rw [jetCostShareBelow_sys e n' b', ← Sys.rank_sys, k] at h
  grw [h, minExcessBelowCost_frame_le e m f f' i n o d b' ⟨t.1, t.2.le⟩, l, r, jetVar_sys c a]
  exact le_of_eq (by field_simp; ring)

end SteinbergForms.Variety.Var
