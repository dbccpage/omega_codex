import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionStatement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}}

def HasGoodReduction (d : ℕ) (f : X ⟶ Spec (.of k)) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) (p : X ⟶ Y),
    IsSmoothProper d f₀ ∧ IsPullback p f f₀ (Spec.map (CommRingCat.ofHom (UnitarySimilitudeShimura.LocalizedIntegers.toK v)))

def IsLFunctionOutside (G : HeightOneSpectrum (𝓞 k) → Prop) (f : X ⟶ Spec (.of k)) {b : ℕ} (i : ℕ) (A : AutomorphicTensorProduct.Isob k)
    (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b) (D : LocalFactors k) (m : ℕ) : Prop :=
  ∃ S P, (∀ v ∈ S, ¬ G v) ∧ IsLFunction S P i A U D m ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c σ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)),
    IsCohomology f i ρ → IsGaloisSide S P i A U D m c σ ρ

def GoodReduction : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ i, ∃ b, HasBettiNumber CharactersWithLocalConditions.Qb f i b ∧ (2 * d < i → b = 0) ∧
    ∃ A U D m, IsLFunctionOutside (HasGoodReduction d f) f (b := b) i A U D m

end MainClauses.ArithmeticGeometry.Proper
