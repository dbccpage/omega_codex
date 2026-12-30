import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.NearlyFilledSubspaces
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.DepthRatio
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section

namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Set
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out y)

def Filled.HasFormOfSmallImage (𝒬 : Set (Chow.Problem K n G)) : Prop := ∀ β > 0, ∀ Q ∈ 𝒬, Disjoint Q.sites Y.sites → ∀ α κ, Q.Fills univ α κ →
  ∃ f ∈ Y.ring, α - β ≤ Y.gauss.rank f ∧ ∀ᶠ x in Y.large, ∃ a, Q.AddsSmallColength 𝒰 (Chow.overshoot (n - 1) (β / 2)) κ β (Y.pt x) a ∧ Limited 𝒰 a ∧
    (∀ i, Q.new * a i = a i ∧ ‖a i‖ ≤ 1 ∧ (a i).On Q.freeᶜ) ∧ (f x).val.range = (limitBoundedOperator V a).val.range

end SteinbergForms.Filling
