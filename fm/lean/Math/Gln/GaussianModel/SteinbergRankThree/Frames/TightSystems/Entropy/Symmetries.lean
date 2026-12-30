import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.HullIntegralCost
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Profile G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.Symmetries Φ} {φ : Φ}

theorem Symmetries.ThickPointsRational.jetEnt_conj (h : R.ThickPointsRational) (x : X.Over R.const R.field) (e : S.IsCell E) (e' : S.IsCell ((R.scaling φ).app E)) :
    v.jetEnt ((R.scaling φ).app E) (R.conj φ X) = v.jetEnt E X := by
  have y := R.over_conj φ x
  rw [cost_jetEnt_eq_integral e (R.over x), cost_jetEnt_eq_integral e' y]
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  have m := R.le n
  have b := R.field.inf m a
  rw [R.conj_sys φ n a] at y ⊢
  have ⟨n', a', _⟩ := Sys.over_sys.1 y
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun τ t => ?_
  simp only [normalisedTruncatedJetCostRank_sys e' n' a', normalisedTruncatedJetCostRank_sys e (R.const_le n) (R.field_le a), (R.act φ).exc_apply_apply m a]
  congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le t.1.le fun σ s => ?_
  have k : σ ∈ Set.Ioo 0 1 := ⟨s.1, s.2.trans t.2⟩
  rw [← (R.act φ).exc_apply_apply m (h.mem e.small e.ne_zero k b), h.act φ e.small e'.small e.ne_zero k b, (R.act φ).map_inf m a]

end SteinbergRankThree.Surface.Var
