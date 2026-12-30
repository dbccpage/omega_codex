import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.ConvergentFamily
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Ultralimit
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Main
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations GaussianFoundations.Laurent
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] {R ι : Type} [Ring R] [Algebra ℂ R] [HasDim R] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {e : Bool ↪ ι}

theorem HasNearlyFlatSheaves.exists_sheaf (h : HasNearlyFlatSheaves R τ (fun V _ _ => EmbedsInFiniteFree R V) e) (ρ : Realises K R) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L) (_ : HasCompl L), Derived K L ∧
      ∃ F : Layers.Sheaf (Op L)ᵐᵒᵖ (Op L) ι τ, F.Violates ∧ F.HasHeight := by
  obtain ⟨I, 𝒰, N, a, t, h⟩ := Average.exists_converges h
  have : Unbounded (𝒰 : Filter I) := ⟨N, t⟩
  exact h.exists_sheaf ρ
