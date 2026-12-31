import Gln.Results.AllFields.ProperMotives.Defs
import Gln.Results.AllFields.ProperMotives.ProjectorStatement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.GoodReductionStatement
import Gln.Results.Clauses.Motives.Correspondences.ChowStatement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Complete

open Proper (IsSmoothProper HasBettiNumber)

open Projector in
def Endomorphisms : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), (∀ e ∈ p.coeff.support, IsPeriodic e) → ∀ (i : ℕ) (m : ℤ),
    (IsIdempotentElem p → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) ∧
    ((IsIdempotentElem p ∨ ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) →
      ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (pullBack ℓ i) p.coeff) m n P)

open Projector in
def Traces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ e : End (Over.mk f), IsPeriodic e → ∀ i : ℕ,
    (∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.Finite ℚ_[ℓ] (Cohomology f ℓ i) ∧ (∀ g, Commute (pullBack ℓ i e) (galois f ℓ i g)) ∧
      LinearMap.trace ℚ_[ℓ] _ (pullBack ℓ i e) = a) ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ g : Gal(CharactersWithLocalConditions.Qb/k), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ∀ r : ℕ, ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal →
        LinearMap.trace ℚ_[ℓ] _ (pullBack ℓ i e * galois f ℓ i g⁻¹ ^ r) = a

section

variable {F : Type} [Field F] {X : Scheme.{0}}

abbrev fibre (f : X ⟶ Spec (.of F)) : UnitarySimilitudeShimura.bc f (algebraMap F (AlgebraicClosure F)) ⟶ Spec (.of (AlgebraicClosure F)) := Limits.pullback.snd f _

structure Correspondence (d : ℕ) (f : X ⟶ Spec (.of F)) where
  Z : Scheme.{0}
  g : Z ⟶ Spec (.of F)
  a : Z ⟶ X
  b : Z ⟶ X
  ha : a ≫ f = g
  hb : b ≫ f = g
  pure : Chow.IsPure d g

def Correspondence.act {d : ℕ} {f : X ⟶ Spec (.of F)} (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (c : Correspondence d f) : Module.End ℚ_[ℓ] (Rest.Proj.Cohomology f ℓ i) :=
  Chow.gysin ℓ d (fibre f) (UnitarySimilitudeShimura.bcMap (algebraMap F (AlgebraicClosure F)) c.b c.hb) i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.bcMap (algebraMap F (AlgebraicClosure F)) c.a c.ha) i

variable [NumberField F]

def HasGoodReduction (d : ℕ) (f : X ⟶ Spec (.of F)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) (φ : Localization.AtPrime v.asIdeal →ₐ[𝓞 F] F) (p : X ⟶ Y),
    IsSmoothProper d f₀ ∧ IsPullback p f f₀ (Spec.map (CommRingCat.ofHom φ.toRingHom))

def IsTwistedCohomology (f : X ⟶ Spec (.of F)) (i : ℕ) (m : ℤ) {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ ρ₀, IsCohomology f i ρ₀ ∧ Field.IsTwist ρ₀ m ρ

end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

open Rest.Proj in
def EndomorphismsOver : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), (∀ e ∈ p.coeff.support, IsPeriodic e) → ∀ (i : ℕ) (m : ℤ),
    (IsIdempotentElem p → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) ∧
    ((IsIdempotentElem p ∨ ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) →
      ∃ n P, IsAutomorphicMotive ε rec (fun ℓ _ => combination (pullBack ℓ i) p.coeff) m n P)

def Duality : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → IsVariety d (fibre f) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] i j (h : i + j = 2 * d) (x : Rest.Proj.Cohomology f ℓ i), (∀ y, Chow.trace ℓ d (fibre f) (Chow.adicCupProduct _ h x y) = 0) → x = 0) ∧
    (∀ c : Correspondence d f, Chow.IsPure d (fibre c.g) ∧ ∀ i : ℕ, ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∀ G, Chow.IsGysin d (fibre f) (UnitarySimilitudeShimura.bcMap (algebraMap F (AlgebraicClosure F)) c.b c.hb) G ↔
        G = Chow.gysin ℓ d (fibre f) (UnitarySimilitudeShimura.bcMap (algebraMap F (AlgebraicClosure F)) c.b c.hb) i) ∧
      Module.Finite ℚ_[ℓ] (Rest.Proj.Cohomology f ℓ i) ∧ (∀ g, Commute (c.act ℓ i) (Rest.Proj.galois f ℓ i g)) ∧ LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a) ∧
    (∀ (Z : Scheme.{0}) (e : Z ⟶ Limits.pullback f f), IsClosedImmersion e → IsIntegral Z → topologicalKrullDim Z = d → Chow.IsPure d (e ≫ Limits.pullback.fst f f ≫ f)) ∧
    ∀ c : Rest.Proj.Correspondence d f, ∃ h : Chow.IsPure d c.g, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Correspondence.act ℓ i ⟨c.C, c.g, c.c₁, c.c₂, c.h₁, c.h₂, h⟩ = c.act ℓ i

def Motives : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E] (p : Correspondence d f →₀ E) (i : ℕ) (m : ℤ),
    (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (Rest.Proj.combination (Correspondence.act ℓ i) p j)) →
    ∃ n P, Rest.Proj.IsAutomorphicMotive ε rec (fun ℓ _ => Rest.Proj.combination (Correspondence.act ℓ i) p) m n P

def Twists : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ (i : ℕ) (m : ℤ), ∃ (b : ℕ) (ψ : AutomorphicRepresentation.Fam F b) (D : _) (t : ℕ),
    HasBettiNumber (AlgebraicClosure F) f i b ∧ Field.IsLFunction ε rec (i + 2 * m) ψ D t ∧
    (∃ C η Λ, Field.IsCompleted D (i + 2 * m) (Multiset.replicate t 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 2 * m + 1 - s)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin b) (PadicAlgCl ℓ), IsTwistedCohomology f i m ρ) ∧
      ∀ (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ), IsTwistedCohomology f i m ρ → Field.IsGaloisSide rec (i + 2 * m) ψ D t ι ρ

def TateTwistSubquotients : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ (i : ℕ) (m : ℤ) (ℓ r n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)),
    IsTwistedCohomology f i m ρ → IsSubquotient τ ρ → ∃ ψ D t, Field.IsLFunction ε rec (i + 2 * m) ψ D t ∧ Field.IsGaloisSide rec (i + 2 * m) ψ D t ι τ ∧
      (IsIrreducible τ → ∀ (ℓ' r' : ℕ) [Fact ℓ'.Prime] (ι' : PadicAlgCl ℓ' ≃+* ℂ) (ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r') (PadicAlgCl ℓ')),
        IsTwistedCohomology f i m ρ' → ∃ τ', IsSubquotient τ' ρ' ∧ IsIrreducible τ' ∧ Field.IsGaloisSide rec (i + 2 * m) ψ D t ι' τ')

def GoodReduction : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → (∀ v, Field.HasGoodReduction d f v → HasGoodReduction d f v) ∧
    (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F), IsSmoothProper d (Field.toModel f σ) ∧
      (∀ v, HasGoodReduction d f v ↔ Proper.HasGoodReduction d (Field.toModel f σ) (AutomorphicRepresentationsGL.plE σ v)) ∧
      ∀ θ, Field.IsChart σ θ → ∀ (ℓ r i : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
        IsCohomology f i ρ ↔ IsCohomology (Field.toModel f σ) i (ρ.comp θ.toMonoidHom)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ S, ¬ HasGoodReduction d f v) ∧ ∀ i, ∃ b, HasBettiNumber (AlgebraicClosure F) f i b ∧ (2 * d < i → b = 0) ∧
      ∃ (ψ : AutomorphicRepresentation.Fam F b) (D m P : _), Proper.IsLFunctionOverField ε rec ψ D m f S P i ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F), ∃ A U, Model.Has σ ψ A ∧
        Proper.IsLFunction (b := b) (S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding) (fun v => P ((AutomorphicRepresentationsGL.plE σ).symm v)) i A U (D.along σ) m ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c ι) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)), IsCohomology (Field.toModel f σ) i ρ →
          Proper.IsGaloisSide (S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding) (fun v => P ((AutomorphicRepresentationsGL.plE σ).symm v)) i A U (D.along σ) m c ι ρ

def Result : Prop := Endomorphisms ∧ Traces ∧ ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  Rest.Proj.Endomorphisms ε rec F ∧ EndomorphismsOver ε rec F ∧ Motives ε rec F ∧ Twists ε rec F ∧ TateTwistSubquotients ε rec F ∧ GoodReduction ε rec F

end MainClauses.ArithmeticGeometry.Complete
