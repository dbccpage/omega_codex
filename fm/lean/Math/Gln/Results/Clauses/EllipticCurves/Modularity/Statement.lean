import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependenceStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement
import Gln.Results.Clauses.LFunctions.Poles.Statement
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ConductorFunctionalEquation
import Gln.Reciprocity.FontaineMazur.EllipticCurves.Defs
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.EllipticCurvesStatement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Complex
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Elliptic

open Etale FontaineMazurTheory.Elliptic

def coefficient {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : ℤ := if TotallyRealModularity.Good W v then TotallyRealModularity.a W v else TotallyRealModularity.badReductionCoefficient W v

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] (W : WeierstrassCurve k) (A : AutomorphicTensorProduct.Isob k) (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ 2) (D : LocalFactors k)
  (f : HeightOneSpectrum (𝓞 k) → ℕ)

structure IsLFunction : Prop where
  system : IsRationalSystem 1 A U D 0
  rank : AutomorphicTensorProduct.rank A = 2
  automorphic : D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A
  euler (v s) : D.linv v s = aeval ((TotallyRealModularity.q v : ℂ) ^ (-s)) (factor W v) ∧
    D.linv v s = 1 - coefficient W v * (TotallyRealModularity.q v : ℂ) ^ (-s) + if TotallyRealModularity.Good W v then (TotallyRealModularity.q v : ℂ) ^ (1 - 2 * s) else 0
  satake (v) : (TotallyRealModularity.Good W v ↔ ∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ (TotallyRealModularity.Good W v → AutomorphicTensorProduct.satI A v = (X ^ 2 - C (TotallyRealModularity.a W v) * X + C (TotallyRealModularity.q v : ℤ)).aroots ℂ)
  hodge (τ) : D.hodge τ = {0, 1}
  conductor : (Function.support f).Finite ∧ (∀ v, IsArtinExponent (U v) (f v)) ∧ TotallyRealModularity.IsCond W f
  equation : ∃ (N : ℕ) (L Λ : ℂ → ℂ) (η : ℂ), N = (discr k).natAbs ^ 2 * ∏ᶠ v, TotallyRealModularity.q v ^ f v ∧ Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s ∧ HasProd (fun v => (D.linv v s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = (N : ℂ) ^ ((s - 1 / 2) / 2) * Gammaℂ s ^ Module.finrank ℚ k * L s) ∧
    (η = 1 ∨ η = -1) ∧ (∀ s, Λ s = η * Λ (2 - s)) ∧ (∀ s, Λ s = 0 → s.re = 1) ∧ IsCompleted D 1 0 N η Λ
  cuspidal : (∀ (e : k →+* ℂ) α, ¬HasComplexMultiplier (W.map e) α) ∨ ¬GeneralLinearForms.MainStatements₂.Elliptic.HasField W → A.card = 1

structure IsGaloisSide {ℓ : ℕ} [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (H : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin 2) (PadicAlgCl ℓ)) : Prop where
  unique (B) : Matches σ (H.comp c.autCongr.symm.toMonoidHom) B ↔ B = A
  away (v) : (ℓ : 𝓞 k) ∉ v.asIdeal → (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne H v V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne H v V → WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A
  semisimplification : (∃ R, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification H R) ∧ ∀ R, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification H R → IsGeometric (R.comp c.autCongr.symm.toMonoidHom) ∧
    IsRealization 1 A U D 0 c σ R ∧ ∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → (V.map σ.toRingHom).Iso (U v)
  crystalline (R v) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification H R → (ℓ : 𝓞 k) ∈ v.asIdeal →
    (∀ z : 𝓞 k, z ∈ v.asIdeal ↔ ‖e (algebraMap k CharactersWithLocalConditions.Qb z)‖ < 1) → (TotallyRealModularity.Good W v ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline R e)
  cuspidal : (A.card = 1 ↔ IsIrreducible H) ∧ (A.card = 1 → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification H H)

end

def Modularity : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic], ∃ A U D f, IsLFunction W A U D f ∧ Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ (∃ ρ, IsTateRep (ℓ := ℓ) W ρ) ∧
      ∀ (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) ρ, IsTateRep W ρ → IsGaloisSide W A U D c σ ((cohomology ρ).comp c.autCongr.toMonoidHom)

open GeneralLinearForms.MainStatements₂.Classical2 in
def OverRationals : Prop := (∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Nonempty (k ≃+* ℚ) → ∀ (W : WeierstrassCurve k) [W.IsElliptic], ∃ (N : ℕ), ∃ g b η,
    Normal (.hol 1) (1 : DirichletCharacter ℂ N) g b 0 η ∧ (∀ v, rt (TotallyRealModularity.q v) * b (TotallyRealModularity.q v) = coefficient W v) ∧ TotallyRealModularity.IsCond W (fun v => N.factorization (TotallyRealModularity.q v)) ∧
    (∀ A U D f, IsLFunction W A U D f → f = fun v => N.factorization (TotallyRealModularity.q v)) ∧
    ∀ (M : ℕ) g' b' η', Normal (.hol 1) (1 : DirichletCharacter ℂ M) g' b' 0 η' → (∀ᶠ v in Filter.cofinite, rt (TotallyRealModularity.q v) * b' (TotallyRealModularity.q v) = coefficient W v) → M = N ∧ g' = g

def Result : Prop := Modularity ∧ OverRationals

end MainClauses.ArithmeticGeometry.Elliptic
