import Gln.Results.Clauses.AutomorphicForms.Newforms.Statement

set_option autoImplicit false

open NumberField Filter Complex

namespace MainClauses.ArithmeticGeometry.Newform
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

def OnePlace (k : Fld) [NumberField k] : Prop := (∀ v : AutomorphicTensorProduct.Pl k, (nm v).Prime ∧ ((nm v : ℕ) : 𝓞 k) ∈ v.asIdeal) ∧ Function.Injective fun v : AutomorphicTensorProduct.Pl k => nm v

def St_level : Prop := ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) → OnePlace k → ∀ (π : CF k) (N : ℕ) (w : ℂ), π.f.Unitary → 0 < N → w ≠ 0 →
  (∀ᶠ v in cofinite, localEpsilonFactor {π} v = 1) → (∀ s, w * (N : ℂ) ^ (1 / 2 - s) = epsInf {π} * ∏ᶠ v, localEpsilonFactor {π} v s) → HasLevel {π} N

def St_dual : Prop := ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) → OnePlace k → ∀ (A : Isob k) (β : ℕ → Multiset ℂ),
  (∀ B : Isob k, AutomorphicTensorProduct.Unit B → (∀ᶠ v in cofinite, AutomorphicTensorProduct.satI B v = β (nm v)) → B = A) → (∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, (β (nm v)).card = 2) →
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) (a), GeneralLinearForms.MainStatements₂.Classical2.IsArtin r β a → RestrictsDual A r

end MainClauses.ArithmeticGeometry.Newform
