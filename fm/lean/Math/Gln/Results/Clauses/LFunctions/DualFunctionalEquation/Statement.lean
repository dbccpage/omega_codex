import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter Complex

noncomputable section

namespace MainClauses.ArithmeticGeometry

def inverseTranspose (E : Type) [Field E] (n : ℕ) : GL (Fin n) E →* GL (Fin n) E where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one], by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (show ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ by rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])

def dual {G E : Type} [Group G] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E) : G →* GL (Fin n) E := (inverseTranspose E n).comp τ

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

def LocalFactors.epsilon (D : LocalFactors F) (w : ℤ) (s : ℂ) : ℂ := D.epsInf w * ∏ᶠ v, D.eps v s

structure IsLambda (D : LocalFactors F) (w : ℤ) (m : ℕ) (Λ : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ Λ
  product : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (Λ s / (((s - w / 2) * (s - w / 2 - 1)) ^ m * D.gamma w s))
  zeros : ∀ s, Λ s = 0 → s.re = (w + 1) / 2

structure IsFunctionalEquation (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) (m : ℕ)
    (D D' : LocalFactors F) (Λ Λ' : ℂ → ℂ) : Prop where
  factors : IsSerreFactors σ R D w ∧ ∀ E, IsSerreFactors σ R E w → E = D
  factors_dual : IsSerreFactors σ (dual R) D' (-w) ∧ ∀ E, IsSerreFactors σ (dual R) E (-w) → E = D'
  lambda : IsLambda D w m Λ
  lambda_dual : IsLambda D' (-w) m Λ'
  epsilon : (∀ᶠ v in cofinite, D.eps v = 1) ∧ ∃ (C : ℝ) (η : ℂ), 0 < C ∧ HasArtinConductor σ R C ∧ ‖η‖ = 1 ∧
    ∀ s, D.epsilon w s = η * (C : ℂ) ^ ((w + 1 : ℂ) / 2 - s)
  equation : ∀ s, Λ s = D.epsilon w s * Λ' (1 - s)

def PureFunctionalEquation : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ), IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → IsPure σ R w →
    IsGeometric ((dual R).comp c.autCongr.symm.toMonoidHom) ∧ IsPure σ (dual R) (-w) ∧ IsAutomorphic c σ (dual R) (-w) ∧
    (∃ A, IsExact σ R A (fun _ => w) ∧ IsExact σ (dual R) (AutomorphicTensorProduct.dualI A) (fun _ => -w) ∧
      Matches σ (R.comp c.autCongr.symm.toMonoidHom) A ∧ Matches σ ((dual R).comp c.autCongr.symm.toMonoidHom) (AutomorphicTensorProduct.dualI A)) ∧
    ∃ m D D' Λ Λ', IsTateMultiplicity (R.comp c.autCongr.symm.toMonoidHom) w m ∧ IsFunctionalEquation σ R w m D D' Λ Λ'

def IsFiniteFactors (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (L ε : HeightOneSpectrum (𝓞 F) → ℂ → ℂ) : Prop :=
  ∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V →
    L v = (V.map σ.toRingHom).InverseLFactor₂ ∧ ε v = WeilDeligneTheory.WeilDeligneRep₂.eps (WeilDeligneTheory.ptV F v) (V.map σ.toRingHom) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV F v))

def SemisimpleFunctionalEquation : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → IsSemisimple R →
    ∃ (k : ℕ) (n : Fin k → ℕ) (τ : ∀ j, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)) (w : Fin k → ℤ) (m : Fin k → ℕ)
      (D D' : Fin k → LocalFactors F) (Λ Λ' : Fin k → ℂ → ℂ),
      (∀ g, (R g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧
      (∀ j, IsIrreducible (τ j) ∧ IsGeometric ((τ j).comp c.autCongr.symm.toMonoidHom) ∧ IsPure σ (τ j) (w j) ∧
        IsTateMultiplicity ((τ j).comp c.autCongr.symm.toMonoidHom) (w j) (m j) ∧ IsFunctionalEquation σ (τ j) (w j) (m j) (D j) (D' j) (Λ j) (Λ' j)) ∧
      IsFiniteFactors σ R (∏ j, (D j).linv) (∏ j, (D j).eps) ∧ IsFiniteFactors σ (dual R) (∏ j, (D' j).linv) (∏ j, (D' j).eps) ∧
      (∀ s : ℂ, (∀ j, (w j : ℝ) / 2 + 1 < s.re) → HasProd (fun v => ((∏ j, (D j).linv) v s)⁻¹)
        ((∏ j, Λ j s) / ∏ j, ((s - w j / 2) * (s - w j / 2 - 1)) ^ m j * (D j).gamma (w j) s)) ∧
      (∀ s : ℂ, (∀ j, -(w j : ℝ) / 2 + 1 < s.re) → HasProd (fun v => ((∏ j, (D' j).linv) v s)⁻¹)
        ((∏ j, Λ' j s) / ∏ j, ((s + w j / 2) * (s + w j / 2 - 1)) ^ m j * (D' j).gamma (-w j) s)) ∧
      (∀ s, ∏ j, Λ j s = ((∏ j, (D j).epsInf (w j)) * ∏ᶠ v, (∏ j, (D j).eps) v s) * ∏ j, Λ' j (1 - s)) ∧
      ∀ s, ∏ j, Λ j s = 0 → ∃ j, s.re = (w j + 1) / 2

def FunctionalEquation : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧ NormPowers ∧
  PureFunctionalEquation ∧ SemisimpleFunctionalEquation

end MainClauses.ArithmeticGeometry
