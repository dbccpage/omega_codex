import Gln.Reciprocity.LocalLanglands.Conjugates.FinitePart
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Filter

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC rationalityField IsIsomorphicRep FiniteAdelicGLAwayFrom)
open AutomorphicTensorProduct (CF Isob Pl rank satI SphI cf)
open LocalLanglandsTheory.ConjugatesUnderAutComplex (IsDefinedOver recTateNormalised)
open MainClauses.ArithmeticGeometry (normTwist IsLAlgebraic)

def Factors {F : Type} [Field F] [NumberField F] {n : ℕ} (ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)) (σ : ∀ v : Pl F, Rp (GLv (Fin n) v)) : Prop :=
  ρ.Good ∧ ∀ v, ∃ j : (σ v).Y →ₗ[ℂ] ρ.Y, j ≠ 0 ∧ ∀ g y, j ((σ v).π g y) = ρ.π (LocalLanglandsTheory.ConjugatesUnderAutComplex.FinPart.em v g) (j y)

section
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] (γ : ℂ ≃+* ℂ) (A A' : Isob F)
def IsComponent {n : ℕ} (v : Pl F) (σ : Rp (GLv (Fin n) v)) : Prop := σ.Good ∧ AutomorphicRepresentationsGL.rec' (ptV F v) (Fin n) σ = LocalLanglandsTheory.finiteParameter (ptV F v) A
def IsFinitePart {n : ℕ} (ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)) : Prop := ∃ σ, (∀ v, IsComponent A v (σ v)) ∧ Factors ρ σ
def IsCAlgebraic : Prop := ∀ π ∈ A, ∀ e : F →+* ℂ, ∀ z ∈ π.f.inf e, ∃ a : ℤ, z = a + ((rank A : ℂ) - 1) / 2
def lTwist : Isob F := A.map (normTwist ((1 - (rank A : ℂ)) / 2))
def cTwist {r : ℕ} (Q : Cusp F (Fin r)) : Cusp F (Fin r) := Q.twAbs (((r : ℂ) - rank A) / 2)
def heckeField : IntermediateField ℚ ℂ := .adjoin ℚ {x | ∃ v k, SphI A v ∧ x = (satI A v).esymm k}

structure IsConjugateSum : Prop where
  algebraic : IsCAlgebraic A'
  rank_eq : rank A' = rank A
  components v (σ σ' : Rp (GLv (Fin (rank A)) v)) : IsComponent A v σ → (IsComponent A' v σ' ↔ IsAutC γ σ σ')
  finitePart (ρ ρ' : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ (rank A))) : IsFinitePart A ρ → (IsFinitePart A' ρ' ↔ IsAutC γ ρ ρ')
  exponents (e : F →+* ℂ) : BaseChangeAndInduction.pE A' (γ.toRingHom.comp e) = BaseChangeAndInduction.pE A e
  satake v : SphI (lTwist A) v → SphI (lTwist A') v ∧ satI (lTwist A') v = (satI (lTwist A) v).map γ
  members : Multiset.Rel (fun π π' => ∃ Q : Cusp F (Fin π.rk), π' = cf Q π.2 ∧ LocalLanglandsTheory.ConjugatesUnderAutComplex.IsConjugateForm γ (cTwist A π.f) (cTwist A Q)) A A'

structure IsRationalSum : Prop where
  conjugate γ : ∃ A', IsConjugateSum γ A A' ∧ ∀ A₁ : Isob F,
    (∀ᶠ v in cofinite, ∃ σ σ₁ : Rp (GLv (Fin (rank A)) v), IsComponent A v σ ∧ IsComponent A₁ v σ₁ ∧ IsAutC γ σ σ₁) → A₁ = A'
  finite : FiniteDimensional ℚ (heckeField (lTwist A))
  realOrCM : IsTotallyReal (heckeField (lTwist A)) ∨ IsCMField (heckeField (lTwist A))
  stabiliser γ : IsConjugateSum γ A A ↔ ∀ a ∈ heckeField (lTwist A), γ a = a
  field (ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ (rank A))) : IsFinitePart A ρ →
    rationalityField ρ = heckeField (lTwist A) ∧ (∀ γ, IsAutC γ ρ ρ ↔ ∀ a ∈ rationalityField ρ, γ a = a) ∧ IsDefinedOver ρ (rationalityField ρ)
  fields (σ : ∀ v : Pl F, Rp (GLv (Fin (rank A)) v)) : (∀ v, IsComponent A v (σ v)) →
    (⨆ v, rationalityField (σ v)) = heckeField (lTwist A) ∧ ∀ v, IsDefinedOver (σ v) (rationalityField (σ v))
  members : ∀ π ∈ A, LocalLanglandsTheory.ConjugatesUnderAutComplex.IsRationalForm (cTwist A π.f)

structure Choices : Prop where
  component v : ∃ σ : Rp (GLv (Fin (rank A)) v), ∀ σ', IsComponent A v σ' ↔ IsIsomorphicRep σ σ'
  finitePart : ∃ ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ (rank A)), ∀ ρ', IsFinitePart A ρ' ↔ IsIsomorphicRep ρ ρ'
  parameters v (σ : Rp (GLv (Fin (rank A)) v)) : IsComponent A v σ → recTateNormalised (ptV F v) σ = LocalLanglandsTheory.finiteParameter (ptV F v) (lTwist A)
  unramified : (∀ᶠ v in cofinite, SphI A v) ∧ ∀ v, (SphI (lTwist A) v ↔ SphI A v) ∧ ∀ σ : Rp (GLv (Fin (rank A)) v), IsComponent A v σ →
    (σ.Sph ↔ SphI A v) ∧ (σ.Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM σ α) ∧ ∀ α, AutomorphicRepresentationsGL.HeckeM σ α → satI A v = AutomorphicRepresentationsGL.ms α
  algebraic : (IsCAlgebraic A ↔ IsLAlgebraic (lTwist A)) ∧ (IsCAlgebraic A ↔ ∀ π ∈ A, LocalLanglandsTheory.ConjugatesUnderAutComplex.IsCAlgebraic (cTwist A π.f))
  onto : ∃! A₀, lTwist A₀ = A
  cuspidal (π : CF F) : A = {π} → (∀ v σ, IsComponent A v σ ↔ π.f.IsLoc v σ) ∧ (∀ ρ, IsFinitePart A ρ ↔ π.f.IsFin ρ) ∧
    cTwist A π.f = π.f ∧ lTwist A = {cf (LocalLanglandsTheory.ConjugatesUnderAutComplex.lTwist π.f) π.2} ∧ heckeField A = ReciprocityAllWeights.GaloisConjugates.heckeField π.f

def HasWeilNumbers (w : ℤ) : Prop := ∃ (E : IntermediateField ℚ ℂ) (m : ℕ), FiniteDimensional ℚ E ∧ ∀ᶠ v : Pl F in cofinite, (∀ k, (satI A v).esymm k ∈ E) ∧
  ∀ z ∈ satI A v, IsIntegral ℤ ((Ideal.absNorm v.asIdeal : ℂ) ^ m * z) ∧ ∀ γ : ℂ ≃+* ℂ, ‖γ z‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2)
def HasGaloisRepresentation {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ ∧ MainClauses.ArithmeticGeometry.IsSemisimple ρ ∧
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite ∧
    MainClauses.ArithmeticGeometry.Matches σ ρ A
end

def ClozelConjectureIsobaricSums : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (A : Isob F), A ≠ 0 → Choices A ∧ (IsCAlgebraic A → IsRationalSum A)

def ConverseAdic : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (A : Isob F),
  (∀ w : ℤ, (IsLAlgebraic A ∧ ∀ e : F →+* ℂ, ∀ a ∈ BaseChangeAndInduction.pE A e, a.2 = -(w : ℂ) / 2) ↔ HasWeilNumbers A w ∧ HasGaloisRepresentation A σ) ∧
  (A.card = 1 → (IsLAlgebraic A ↔ (∃ w, HasWeilNumbers A w) ∧ HasGaloisRepresentation A σ))

def ConverseZero : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (A : Isob F), AutomorphicTensorProduct.Unit A → (MainClauses.ArithmeticGeometry.Artin.IsArtinType A → IsLAlgebraic A) ∧
  List.TFAE [MainClauses.ArithmeticGeometry.Artin.IsArtinType A,
    ∃ (E : IntermediateField ℚ ℂ) (C : ℝ), FiniteDimensional ℚ E ∧ ∀ᶠ v : Pl F in cofinite,
      (satI A v).sum ∈ E ∧ IsIntegral ℤ (satI A v).sum ∧ ∀ γ : ℂ ≃+* ℂ, ‖γ (satI A v).sum‖ ≤ C,
    ∃ T : Set ℂ, T.Finite ∧ ∀ᶠ v : Pl F in cofinite, (satI A v).sum ∈ T,
    ∃ T : Set ℂ, IsClosed T ∧ T.Countable ∧ ∀ᶠ v : Pl F in cofinite, (satI A v).sum ∈ T]

def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ClozelConjectureIsobaricSums ∧ ConverseAdic ∧ ConverseZero

end SectionsAndComplements.Close.RationalityOfParameters
