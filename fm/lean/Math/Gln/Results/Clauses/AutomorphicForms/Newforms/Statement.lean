import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Newform
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

variable {k : Fld} [NumberField k]

def HasLevel (A : Isob k) (N : ℕ) : Prop := ∀ v : AutomorphicTensorProduct.Pl k,
  (∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), WeilDeligneRep₂.par V = finiteParameter (ptV k v) A) ∧
  ∀ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), WeilDeligneRep₂.par V = finiteParameter (ptV k v) A → IsArtinExponent V (N.factorization (nm v))

def RestrictsDual (A : Isob k) {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) : Prop :=
  ∀ (ι : E →+* Qb) (g : GQ) (σ : Gal(E/ℚ)), (∀ x, ι (σ x) = g (ι x)) →
    (∀ (P : Ideal (𝓞 Qb)) c, P.IsMaximal → g ∈ WW k P → finiteParameterCharacter A P g c = (r σ⁻¹).val.trace) ∧
    ∀ (e : Qb →+* ℂ) u, characterOnComplexUnits A (along e 1 k) u = d ∧ ((∀ a, e (g a) = conj (e a)) → characterOnNontrivialCoset A (along e 1 k) u = (r σ).val.trace)

variable (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (e : ℕ) (η : ℂ)

def HasEigenvalues (A : Isob k) : Prop := AutomorphicTensorProduct.Unit A ∧ ∀ᶠ v in cofinite, AutomorphicTensorProduct.SphI A v ∧ AutomorphicTensorProduct.satI A v = two (b (nm v)) (χ (nm v))

structure IsLocalGlobal (π : CF k) : Prop where
  rank : π.rk = 2
  exponents : ∀ τ, π.f.inf τ = {κ.s, -κ.s}
  tempered : TemperedFin {π} ∧ TemperedInf {π}
  euler : ∀ v s, localLFactorInv {π} v s = 1 - b (nm v) * (nm v : ℂ) ^ (-s) + χ (nm v) * ((nm v : ℂ) ^ (-s)) ^ 2
  gamma : shifts {π} = κ.shifts e 1
  level : HasLevel {π} N
  rootNumber : (∀ᶠ v in cofinite, localEpsilonFactor {π} v = 1) ∧ ∀ s, sign κ e η * (N : ℂ) ^ (1 / 2 - s) = epsInf {π} * ∏ᶠ v, localEpsilonFactor {π} v s
  riemann : ∃ Λ, Completes (localLFactorInv {π}) (shifts {π}) 0 N (sign κ e η) Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
  algebraic : κ = .hol 0 ∨ κ = .maass 0 → ∃ M > 0, ∀ p : ℕ, p.Prime → (∀ z ∈ roots χ b p, z ^ M = 1) ∧ IsIntegral ℤ (b p)
  artin : (κ = .hol 0 ∨ κ = .maass 0 → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin 2) ℂ),
      Function.Injective r ∧ IsIrreducible r ∧ Belongs κ χ b r e) ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ), Belongs κ χ b r e → RestrictsDual {π} r

def LocalGlobal : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧
  (∀ (κ N) (χ : DirichletCharacter ℂ N) (f a), IsNew κ χ f a → ∃ (x : ℂ), ∃ b e η, Normal κ χ (x • f) b e η) ∧ ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) →
  ∀ (κ N) (χ : DirichletCharacter ℂ N) (f b e η), Normal κ χ f b e η →
    ∃ π : CF k, (∀ A : Isob k, HasEigenvalues χ b A ↔ A = {π}) ∧ IsLocalGlobal κ χ b e η π

end MainClauses.ArithmeticGeometry.Newform
