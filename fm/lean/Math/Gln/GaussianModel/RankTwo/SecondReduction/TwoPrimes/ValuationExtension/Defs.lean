import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ValuedSubfields
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.BaseField.Divisors
import Gln.GaussianModel.RankTwo.BaseField.Windows
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs

noncomputable section
namespace RankTwoForms.Integers.Total
open GaussianFoundations GaussianFoundations.Galois Maass Planes MeasureTheory ValuedField

variable {τ : Scale} {L Ω K : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Tensor K] [ValuedField K] (W : AllFields τ L) (j : SitedFieldEmbedding L Ω)
  (x : PrimePlace L) (E : SubField Ω) {M : SubField Ω} (σ : PartialFieldEmb M K) (N : SubField K)

structure Whole where
  K' : Lin
  [tensor : Tensor K']
  [valued : ValuedField K']
  emb : PartialFieldEmb N K'
  isValued : emb.IsValued
  point : Maass.PPoint (E ⊔ j.range) K'
  point_eq {ι : Type} [Finite ι] {Y : Ω.Sub ι} : E Y → point Y = emb (σ Y)
  test_compatible {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) {θ} : 0 < θ → test θ f (point (j X)) = testAt (power W x.1 1) x.2 θ f X

attribute [instance] Whole.tensor Whole.valued

def Suffices (H : SubField L) : Prop := ∀ ⦃K : Lin⦄ [Tensor K] [ValuedField K] ⦃M : SubField Ω⦄ (σ : PartialFieldEmb M K) (w : Galois.Point L K) ⦃N : SubField K⦄,
  E ≤ M → (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, H X → M (j X) ∧ σ (j X) = w X) →
    (∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), ∀ θ > 0, test θ f (w X) = testAt (power W x.1 1) x.2 θ f X) →
      IsPart N → (∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : Ω.Sub ι⦄, E Y → N (σ Y)) → Nonempty (Whole W j x E σ N)

class ValuationExtendsToCompositum : Prop where
  out {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [Tensor Ω] [Complete Ω] (W : AllFields τ L) (j : SitedFieldEmbedding L Ω) {E : SubField Ω} :
    IsPart E → ∃ H, IsPart H ∧ ∀ p, ∀ᵐ v ∂placesOver W.primes p, Suffices W j (p, v) E H

end RankTwoForms.Integers.Total
