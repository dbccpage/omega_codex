import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def HasGoodModel {k : CharactersWithLocalConditions.Fld} (d : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (P : Ideal CharactersWithLocalConditions.Zb) : Prop :=
  ∃ (k' : CharactersWithLocalConditions.Fld) (_ : NumberField k') (le : k ≤ k') (w : HeightOneSpectrum (𝓞 k')) (u : UnitarySimilitudeShimura.Over k' w) (X' Y : Scheme.{0})
    (f' : X' ⟶ Spec (.of k')) (f₀ : Y ⟶ Spec (.of (LocalizedIntegers w))) (g : X' ⟶ X) (g₀ : X' ⟶ Y), u.P = P ∧ SP d f₀ ∧
    IsPullback g f' f (spectrumMap₂ (IntermediateField.inclusion le).toRingHom) ∧ IsPullback g₀ f' f₀ (spectrumMap₂ (LocalizedIntegers.toK w))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
