import Gln.GaussianModel.RankTwo.Descent.Pairing.VolumeLimit
import Gln.GaussianModel.RankTwo.Descent.DirectImageModel
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Model.RelationMultiplication
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Descent Filter

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k]

def HasLines (T : Surf k) (α : T.SystemClass₂) : Prop := ∃ X, Varieties.Growth.HasRoots T.V.family X α.1 ∧ T.Approaches X α

def Solves (c : SubField Ω) (R : Set Site) (Γ K : Ω.Sub Unit) (e : ℝ) (C X : Sys Ω) : Prop :=
  ∃ J N A, On Rᶜ N ∧ On Rᶜ A ∧ c J ∧ J ≤ N ⊓ Γ ∧ exc J (A ⊔ K) ≤ e * exc N A ∧ sys J A = C ∧ sys N A = X

def ModelsSolve (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) : Prop :=
  ∀ ⦃Y : Presented k S⦄ ⦃M : Y.Meaning f⦄ ⦃X R Γ A J⦄ ⦃μ δ m a ε : ℝ⦄, M.Multiplies → M.HasHull μ μ → 0 < μ → M.IsModel 1 X →
    Set.Countable R → Disjoint Y.sites R → On R Γ → On R A → J ≤ Y.source ⊓ Γ → M.Takes J A δ → exc (Y.source ⊓ Γ) J ≤ Y.unit * (μ * rk Γ - m) → 0 < a → 0 < ε →
      ∀ᶠ n in hyperfilter ℕ, ∃ C, Solves (S.surf.map f).V.const R (Fun.const k Γ) (fn S f A) (δ + ε) C (X n) ∧
        (m - ε) * (X n).rank ≤ C.rank * (S.surf.map f).V.hull C (fun _ => a) μ

end RankTwoForms.Same.Cuts
