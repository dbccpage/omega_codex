import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.Transfers
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Main

open Filter
open NumberField hiding Place

namespace ReciprocityAllWeights.AdmissibleFields₃

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois

def TracesHaveForms (F : CharactersWithLocalConditions.Fld) [NumberField F] : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ),
    IsArithmetic bad (galois F) w τ → IsIrreducibleTrace (galois F) τ →
    ∃ (f : RamanujanSelberg.Form F) (Z : Completion.System F), Completion.Matches σ.toRingHom w τ Z ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v)

structure At (F : CharactersWithLocalConditions.Fld) [NumberField F] : Prop where
  form : TracesHaveForms F
  exact : FontaineMazurTheory.InducesExactly F
  weights : ∀ {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {π : AutomorphicRepresentationsGL.UC F},
    IsAttached σ.toRingHom w (extendedTrace ρ) π → Continuous ρ → HasDeRhamCoefficients ρ → MatchesWeights σ.toRingHom ρ w π

end ReciprocityAllWeights.AdmissibleFields₃
