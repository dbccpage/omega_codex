import Gln.Results.Clauses.LFunctions.SerreFactors.Statement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Complex

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Fld Qb)

def LThree : Prop := ∀ (k : Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c : Qb ≃ₐ[k] AlgebraicClosure k) (n : ℕ)
  (r : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsGeometric r → IsIrreducible r →
  (∀ e h, HasWeights (r.comp c.autCongr.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1) → (Set.range r).Finite ∨
    (Set.range fun g => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure k) ℓ g.toRingEquiv) • (r g).val).Finite ∨
    IsPure σ (r.comp c.autCongr.toMonoidHom) 1

def LAnalytic : Prop := ∀ (k : Fld) [NumberField k] (D : LocalFactors k) (m C : ℕ) (η : ℂ) (Λ₀ : ℂ → ℂ), (∀ s, D.gamma 1 s = Gammaℂ s ^ m) →
  IsCompleted D 1 0 C η Λ₀ → (∀ s, Λ₀ s = η * Λ₀ (2 - s)) → ∃ L Λ : ℂ → ℂ, (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (L s) ∧ Λ s = Gammaℂ s ^ m * L s) ∧
    Differentiable ℂ Λ ∧ (∀ s, Λ s = η * (C : ℂ) ^ (1 - s) * Λ (2 - s)) ∧ ∀ s, Λ s = 0 → s.re = 1

def LiesOverIffEmbedding : Prop := ∀ (k : Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (v : HeightOneSpectrum (𝓞 k)), (ℓ : 𝓞 k) ∈ v.asIdeal ↔ ∃ e : Qb →+* PadicAlgCl ℓ, IsOver v e

def LGalois : Prop := ∀ (k : Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c : Qb ≃ₐ[k] AlgebraicClosure k) (n : ℕ)
  (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (v V), IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V →
    ((ℓ : 𝓞 k) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      (IsUnramifiedWeilDeligne (x := WeilDeligneTheory.ptV k v) (V.map σ.toRingHom) ↔ ∀ g ∈ 𝔓.inertia Gal(Qb/k), R g = 1) ∧
      (TrivialOnInertia (V.map σ.toRingHom) ↔ ∀ g ∈ 𝔓.inertia Gal(Qb/k), IsNilpotent ((R g).val - 1))) ∧
    (∀ e, IsOver v e → (IsUnramifiedWeilDeligne (x := WeilDeligneTheory.ptV k v) (V.map σ.toRingHom) ↔ IsCrystalline R e) ∧ (TrivialOnInertia (V.map σ.toRingHom) ↔ IsSemistable R e)) ∧
    ∀ c' : Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (R.comp c'.autCongr.symm.toMonoidHom)

end AbelianMotives.ClassicalResults₂.WeightOneSystems
