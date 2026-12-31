import Gln.Results.Clauses.Motives.Projectors.Defs
import Gln.Results.Clauses.EtaleCohomology.Automorphy.Statement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Projector

def IsFrobenius {k : CharactersWithLocalConditions.Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (g : Gal(CharactersWithLocalConditions.Qb/k)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓

def Extends {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} (c : Correspondence d f) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Sp (LocalizedIntegers v)) (p : X ⟶ Y) (c₀ : IntegralCorrespondence f₀) (q : c.C ⟶ c₀.C), IsVariety d f₀ ∧ IsPullback p f f₀ (spectrumMap₂ (LocalizedIntegers.toK v)) ∧
    IsPullback q c.g c₀.g (spectrumMap₂ (LocalizedIntegers.toK v)) ∧ q ≫ c₀.c₁ = c.c₁ ≫ p ∧ q ≫ c₀.c₂ = c.c₂ ≫ p

def St_finite : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (Z Y : Scheme.{0}) (z : Z ⟶ Sp (𝓞 k)) (y : Y ⟶ Sp (𝓞 k)) (a : Z ⟶ Y) (h : a ≫ y = z),
  IsProper z → IsProper y → IsFinite (bcMap (algebraMap (𝓞 k) k) a h) →
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, IsFinite (bcMap (algebraMap (𝓞 k) (LocalizedIntegers v)) a h)

def St_model : Prop := St_finite → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ) (c : Correspondence d f),
  IsVariety d f → ∀ᶠ v in cofinite, Extends c v

def St_count : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f →
  (∀ (c : Correspondence d f) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) g, Commute (c.act ℓ i) (galois f ℓ i g)) ∧
  (∀ e : End (Over.mk f), ∃ c : Correspondence d f, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), c.act ℓ i = pullBack ℓ i e) ∧
  ∀ (c : Correspondence d f) v g, Extends c v → IsFrobenius v g → ∃ N : ℕ → ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ᶠ r in atTop,
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * galois f ℓ i g⁻¹ ^ r) = N r

def St_separate : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ) b P, Etale.IsWeilSystem d f b P →
  ∀ (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (Cohomology f ℓ i)) v g (N : ℕ → ℕ), Etale.HasGoodReduction d f v → IsFrobenius v g →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ᶠ r in atTop,
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (u ℓ i * galois f ℓ i g⁻¹ ^ r) = N r) →
    ∀ i r : ℕ, ∃ t : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → LinearMap.trace ℚ_[ℓ] _ (u ℓ i * galois f ℓ i g⁻¹ ^ r) = t

def St_image : Prop :=
  (∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ))
    (E : Type) [Field E] (I : Type 1) (u : I → Module.End ℚ_[ℓ] (Cohomology f ℓ i)) (p : I →₀ E) (j : E →+* PadicAlgCl ℓ), IsCohomology f i ρ →
    (∀ c g, Commute (u c) (galois f ℓ i g)) → IsIdempotentElem (combination u p j) →
    (∃ (n : ℕ) (T : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination u p j) T) ∧
    ∀ (n : ℕ) (T : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination u p j) T → IsSubquotient T ρ ∧
      ∀ g (s : ℕ), ((T g).val ^ s).trace =
        p.sum fun c a => j a * algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (LinearMap.trace ℚ_[ℓ] _ (u c * galois f ℓ i g ^ s))) ∧
  (∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (E : Type) [Field E] (p : MonoidAlgebra E (End (Over.mk f)))
    (j : E →+* PadicAlgCl ℓ), IsIdempotentElem p → IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) ∧
  ∀ (E : Type) [Field E] [CharZero E] (t : ℕ → E), ∃ Q : Polynomial E, ∀ (K : Type) [Field K] [IsAlgClosed K] (j : E →+* K) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) K), (∀ s, (M ^ s).trace = j (t s)) → M.charpoly = Q.map j

end MainClauses.ArithmeticGeometry.Projector
