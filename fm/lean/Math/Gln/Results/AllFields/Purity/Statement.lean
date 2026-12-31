import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.IntegralRepresentations.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Polynomial

noncomputable section
namespace MainClauses.ArithmeticGeometry.Purity
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open Model (Geometric Eigenvalues)
open _root_.MainClauses.ArithmeticGeometry.Field (Factors IsChart IsLFunction IsGaloisSide)
open IntegralRep (Rep LiesOver IsUnramifiedAt IsWeilInteger cyclotomic)

structure Data (F : Type) [Field F] [NumberField F] (r : ℕ) where
  w : ℤ
  ψ : Fam F r
  D : Factors F
  D' : Factors F
  m : ℕ
  Λ : ℂ → ℂ
  Λ' : ℂ → ℂ

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {ℓ ℓ₁ r : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime]
  (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

def IsCompanion (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ b, Eigenvalues ι ρ v.asIdeal b ∧ Eigenvalues ι₁ ρ₁ v.asIdeal b

structure Belongs (X : Data F r) : Prop where
  side : IsGaloisSide rec X.w X.ψ X.D X.m ι ρ
  equation (k : Fld) [NumberField k] (σ : k ≃+* F) (θ) : IsChart σ θ →
    IsFunctionalEquation ι (ρ.comp θ.toMonoidHom) X.w X.m (X.D.along σ) (X.D'.along σ) X.Λ X.Λ'

structure IsPureSystem (X : Data F r) : Prop where
  main : IsLFunction ε rec X.w X.ψ X.D X.m
  own : Belongs rec ι ρ X
  companions (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) : (∃ ρ₁, Geometric ρ₁ ∧ IsSemisimple ρ₁ ∧ IsCompanion ι ρ ι₁ ρ₁) ∧
    ∀ ρ₁, Geometric ρ₁ → IsCompanion ι ρ ι₁ ρ₁ → Belongs rec ι₁ ρ₁ X

variable {c : ℕ} {n : Fin c → ℕ} (X : ∀ j, Data F (n j))

def HasParts : Prop := ∃ τ : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ),
  (∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧ ∀ j, IsIrreducible (τ j) ∧ Belongs rec ι (τ j) (X j)

structure IsProduct : Prop where
  part (j) : IsLFunction ε rec (X j).w (X j).ψ (X j).D (X j).m ∧ Differentiable ℂ (X j).Λ ∧ Differentiable ℂ (X j).Λ'
  product (s : ℂ) : (∀ j, ((X j).w : ℝ) / 2 + 1 < s.re) → HasProd (fun v => (∏ j, (X j).D.linv v s)⁻¹)
    ((∏ j, (X j).Λ s) / ∏ j, ((s - (X j).w / 2) * (s - (X j).w / 2 - 1)) ^ (X j).m * (X j).D.gamma (X j).w s)
  product_dual (s : ℂ) : (∀ j, -((X j).w : ℝ) / 2 + 1 < s.re) → HasProd (fun v => (∏ j, (X j).D'.linv v s)⁻¹)
    ((∏ j, (X j).Λ' s) / ∏ j, ((s + (X j).w / 2) * (s + (X j).w / 2 - 1)) ^ (X j).m * (X j).D'.gamma (-(X j).w) s)
  equation (s : ℂ) : ∏ j, (X j).Λ s = ((∏ j, (X j).D.epsInf (X j).w) * ∏ᶠ v, ∏ j, (X j).D.eps v s) * ∏ j, (X j).Λ' (1 - s)
  zeros (s : ℂ) : ∏ j, (X j).Λ s = 0 → ∃ j, s.re = ((X j).w + 1) / 2

structure IsMember : Prop where
  geometric : Geometric ρ
  parts : HasParts rec ι ρ X
  finite (k : Fld) [NumberField k] (σ : k ≃+* F) (θ) : IsChart σ θ →
    IsFiniteFactors ι (ρ.comp θ.toMonoidHom) (∏ j, ((X j).D.along σ).linv) (∏ j, ((X j).D.along σ).eps) ∧
    IsFiniteFactors ι (dual (ρ.comp θ.toMonoidHom)) (∏ j, ((X j).D'.along σ).linv) (∏ j, ((X j).D'.along σ).eps)

structure IsSystem : Prop where
  product : IsProduct ε rec X
  own : HasParts rec ι ρ X ∧ IsCompanion ι ρ ι ρ
  companion (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) : ∃ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), Continuous ρ₁ ∧ IsSemisimple ρ₁ ∧
    ∀ ρ₂ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), Continuous ρ₂ → IsSemisimple ρ₂ → (IsCompanion ι ρ ι₁ ρ₂ ↔ ∃ T, ∀ g, ρ₂ g = T * ρ₁ g * T⁻¹)
  member (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) :
    Continuous ρ₁ → IsSemisimple ρ₁ → IsCompanion ι ρ ι₁ ρ₁ → IsMember rec ι₁ ρ₁ X
  weilDeligne (ℓ₁ ℓ₂ : ℕ) [Fact ℓ₁.Prime] [Fact ℓ₂.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ι₂ : PadicAlgCl ℓ₂ ≃+* ℂ)
    (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) (ρ₂ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₂)) :
    Continuous ρ₁ → IsSemisimple ρ₁ → IsCompanion ι ρ ι₁ ρ₁ → Continuous ρ₂ → IsSemisimple ρ₂ → IsCompanion ι ρ ι₂ ρ₂ →
    ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ, IsChart σ θ → ∀ v V₁ V₂, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ₁.comp θ.toMonoidHom) v V₁ →
      ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ₂.comp θ.toMonoidHom) v V₂ → (V₁.map ι₁.toRingHom).Iso (V₂.map ι₂.toRingHom)

def IsIntegralSummand (U : Rep F ℓ r) : Prop :=
  ∃ (m e d : ℕ) (V : Rep F ℓ e) (U' : Gal(AlgebraicClosure F/F) →* GL (Fin d) (PadicAlgCl ℓ)), V.IsIntegral ∧
    ∀ g, (V.mat g).trace = cyclotomic ℓ g ^ m * (U.mat g).trace + (U' g).val.trace
end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

def PureSystems : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ),
  Geometric ρ → Field.IsPure ι ρ w → ∃ X : Data F r, X.w = w ∧ IsPureSystem ε rec ι ρ X

def Criterion : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime],
  (∀ ρ, Geometric ρ → ∃ U : Rep F ℓ r, U.toHom.toMonoidHom = ρ) ∧ ∀ U : Rep F ℓ r,
    List.TFAE [IsIntegralSummand U, GeneralLinearForms.MainStatements₂.Arithmetic U.toHom, ∀ (d : ℕ) (T : Rep F ℓ d), T.IsConstituent U → Geometric T.toHom.toMonoidHom] ∧
    (U.IsIntegral ∨ Geometric U.toHom.toMonoidHom → IsIntegralSummand U) ∧
    (IsSemisimple U.toHom.toMonoidHom → IsIntegralSummand U → Geometric U.toHom.toMonoidHom)

def Systems : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (U : Rep F ℓ r), IsIntegralSummand U →
  ∃ (c : ℕ) (n : Fin c → ℕ) (X : ∀ j, Data F (n j)), IsSystem ε rec ι U.toHom.toMonoidHom X

def Pieces : Prop := ∀ (ℓ r d : ℕ) [Fact ℓ.Prime] (ρ : Rep F ℓ r) (U : Rep F ℓ d), ρ.IsIntegral → (U.IsConstituent ρ → ∃ w, U.IsPiece ρ w) ∧
  ∀ w : ℕ, U.IsPiece ρ w → IsSemisimple U.toHom.toMonoidHom ∨ FontaineMazurTheory.IsDeRham U.toHom.toMonoidHom → Geometric U.toHom.toMonoidHom ∧
    ∀ ι : PadicAlgCl ℓ ≃+* ℂ, ∃ X : Data F d, X.w = w ∧ IsPureSystem ε rec ι (dual U.toHom.toMonoidHom) X ∧
      ∀ v, ¬ LiesOver v ℓ → IsUnramifiedAt U.toHom v → ∀ s, U.eulerFactor ι.toRingHom v s = (X.D.linv v s)⁻¹

def Unramified : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Rep F ℓ r), ρ.IsIntegral → ∃ P : HeightOneSpectrum (𝓞 F) → ℤ[X],
  (∀ v, ¬ LiesOver v ℓ → IsUnramifiedAt ρ.toHom v → ρ.localPolynomial v = (P v).map (Int.castRingHom _)) ∧
  (∀ (d : ℕ) (U : Rep F ℓ d) (w : ℕ), U.IsPiece ρ w → ∀ v, ¬ LiesOver v ℓ → IsUnramifiedAt U.toHom v →
    ∀ z ∈ (U.localPolynomial v).roots, IsWeilInteger (IntegralRep.norm v) w z) ∧
  ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime], ∃ ρ₁ : Rep F ℓ₁ r, Geometric ρ₁.toHom.toMonoidHom ∧ IsSemisimple ρ₁.toHom.toMonoidHom ∧
    (∀ ι ι₁, IsCompanion ι ρ.toHom.toMonoidHom ι₁ ρ₁.toHom.toMonoidHom) ∧ (∀ t, ρ₁.HasExponent t ↔ ρ.HasExponent t) ∧
    ∀ v, ¬ LiesOver v ℓ → ¬ LiesOver v ℓ₁ → IsUnramifiedAt ρ.toHom v →
      IsUnramifiedAt ρ₁.toHom v ∧ ρ₁.localPolynomial v = (P v).map (Int.castRingHom _)

def Result : Prop := (∀ (F : Type) [Field F] [NumberField F], Criterion F ∧ Unramified F) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], PureSystems ε rec F ∧ Systems ε rec F ∧ Pieces ε rec F

end MainClauses.ArithmeticGeometry.Purity
