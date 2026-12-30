import Gln.Results.Clauses.AbelianVarieties.Modularity.Statement
import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section

open NumberField Filter Polynomial

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Constituent GaloisGroup)
open CharactersWithLocalConditions (Fld Qb)

section
variable {k : Fld} [NumberField k] {E : Type} [Field E] (P : RamanujanSelberg.Pl k → E[X])
def IsWeil : Prop := ∀ᶠ v in cofinite, (∀ i, IsIntegral ℤ ((P v).coeff i)) ∧ ∀ e : E →+* ℂ, ∀ z ∈ ((P v).map e).roots, ‖z‖ = √(RamanujanSelberg.q v)
def IsMember {ℓ n : ℕ} [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  Continuous R ∧ IsSemisimple R ∧ ∀ᶠ v in cofinite, Projector.HasPolynomial R v ((P v).map j)
end

def St_system : Prop := ∀ (k : Fld) [NumberField k] (E : Type) [Field E] [NumberField E] (τ : E →+* ℂ) (n : ℕ) (P : RamanujanSelberg.Pl k → E[X]), IsWeil P →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsMember P j R →
    ∃ B U D, IsLFunction (n := n) τ B U D ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c) (σ : PadicAlgCl ℓ ≃+* ℂ) (j : E →+* PadicAlgCl ℓ) (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)),
      (∀ a, σ (j a) = τ a) → IsMember P j R → IsGaloisSide B U D c σ R
def St_weil : Prop := ∀ (k : Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (n : ℕ) (t : Rep k ℓ n) (π : AutomorphicTensorProduct.CF k),
  MainClauses.AbelianCuspForms.Irreducible t → IsWeightOne π → Matches σ (dual t.toMonoidHom) {motivic π} →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (P : RamanujanSelberg.Pl k → E[X]), IsWeil P ∧ ∀ᶠ v in cofinite, MainClauses.AbelianCuspForms.HasPolynomial t v ((P v).map j)
def St_members : Prop := ∀ (k : Fld) [NumberField k], Function.Injective (motivic (k := k)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (n : ℕ)
  (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (B : AutomorphicTensorProduct.Isob k), IsExact σ R B (fun _ => 1) → (∀ e h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h → ∀ a ∈ h, a = 0 ∨ a = 1) →
    ∀ ρ ∈ B, ∃ π, IsWeightOne π ∧ ρ = motivic π
def St_modularity : Prop := St_system → MainClauses.AbelianCuspForms.St_lattice → MainClauses.AbelianCuspForms.Weil → Modularity
def St_semisimple : Prop := MainClauses.AbelianCuspForms.St_lattice → MainClauses.AbelianCuspForms.St_faltings → Semisimplicity
def St_product : Prop := MatchingPairs → MainClauses.AbelianCuspForms.St_lattice → MainClauses.AbelianCuspForms.St_centre_field → MainClauses.AbelianCuspForms.St_constituent → MainClauses.AbelianCuspForms.St_distinct → Product
def St_galoisForm : Prop := St_system → St_weil → St_members → ∀ (k : Fld) [NumberField k], Correspondence k → ∀ (ℓ : ℕ) [Fact ℓ.Prime], MainClauses.AbelianCuspForms.GaloisForm k ℓ

end MainClauses.ArithmeticGeometry.AbelianModularity
