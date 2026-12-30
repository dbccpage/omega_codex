import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Statement
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter Function ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Mixed

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime]

def IsFrobenius (v : HeightOneSpectrum (𝓞 k)) (g : Gal(CharactersWithLocalConditions.Qb/k)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓

structure IsPureMotive (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (τ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) : Prop where
  geometric : IsGeometric (τ.comp c.autCongr.symm.toMonoidHom)
  pure : ∀ᶠ v in cofinite, ∀ g, IsFrobenius v g → ∀ α, (τ g⁻¹).val.charpoly.IsRoot α →
    IsAlgebraic ℚ α ∧ ∀ e : PadicAlgCl ℓ →+* ℂ, ‖e α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ w
  automorphic : IsAutomorphic c σ τ w
  monodromy : WeightMonodromyEveryPrime.AtEveryPrime τ (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)

def IsPureSpace (σ : PadicAlgCl ℓ ≃+* ℂ) (w : ℤ) (T : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) : Prop :=
  ∃ (n : ℕ) (τ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), T.HasMatrix τ ∧ IsPure σ τ w

end

def Strictness : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (H H' : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) (W W') (φ : H.V →ₗ[ℚ_[ℓ]] H'.V),
    IsWeightFiltration H W → IsWeightFiltration H' W' → H.IsMap H' φ → ∀ w, (W w).map φ = LinearMap.range φ ⊓ W' w

def St_Gr : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (w : ℤ) (T : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]), IsMotivic w T →
  (∃ (n : ℕ) (τ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), T.HasMatrix τ) ∧
    ∀ (n) (τ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) c σ, T.HasMatrix τ → IsPureMotive c σ τ w ∧ IsPure σ τ w

def St_Strict : Prop := Strictness ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (H : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]),
  (∀ w w', IsMotivic w H → IsMotivic w' H → w ≠ w' → Subsingleton H.V) ∧
  ∀ W, IsWeightFiltration H W → ∀ σ W', H.IsFiltration (IsPureSpace σ) W' ↔ W' = W

end MainClauses.ArithmeticGeometry.Mixed
