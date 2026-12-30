import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Defs

noncomputable section
namespace SteinbergForms.Leaf.Setting.Fun
open GaussianFoundations Maass RankTwoForms MeasureTheory
open SteinbergRankThree (Bop AdicField)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} (φ : L.Fun) (Y : Set (Pt n)) (w : Pt n → ℝ≥0)

def LocallyNear : Prop := ∀ Ω ⊆ Y, Affinoid Ω → ∃ t : Finset (Set (Pt n)), Ω ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ φ.Near V w

def Compact : Prop := ∃ B, Bounded B ∧ φ.IsBoundedByPow .univ Bᶜ 0

def HasSeries (S : L.Fun) : Prop := ∀ᶠ t : Finset Γ in .atTop, (S - ∑ γ ∈ t, L.act γ φ).IsBoundedByPow .univ Y w

end SteinbergForms.Leaf.Setting.Fun
