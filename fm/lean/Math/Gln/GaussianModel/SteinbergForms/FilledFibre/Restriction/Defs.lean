import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusRing
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}

structure Region.Holds (X : Region L) (Z : Levels C 𝒰 out) where
  index : O → ℕ
  tendsto : Tendsto (index ∘ out) 𝒰 X.𝒦
  sites : C.room 4 ⊆ X.sites
  leaves : C.leaves ⊆ X.Z.O
  inside : ∃ μ > 0, ∀ᶠ i in 𝒰, (Z.plan i).area.centre ∈ X.A.set μ

def Region.Holds.Gives {X : Region L} {Z : Levels C 𝒰 out} (H : X.Holds Z) (V : ValuedPow 𝒰 1 K) (l : Filter (I → G × Pt (m + 1)))
    (a : ℕ → G × Pt (m + 1) → Bop K) (f : (I → G × Pt (m + 1)) → Bop V.K) : Prop :=
  ∀ᶠ x in l, (∀ᶠ i in 𝒰, (x i).1 ∈ X.Z.O) → f x = limitBoundedOperator V fun i => a (H.index (out i)) (x i)

end SteinbergForms.Filling.Stokes
