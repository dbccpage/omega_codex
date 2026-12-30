import Mathlib

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Matrix Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

attribute [local instance] MvPolynomial.gradedAlgebra in
def IsVariety (d : ℕ) {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  SmoothOfRelativeDimension d f ∧ ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧ e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = f

section

variable {ℓ r : ℕ} [Fact ℓ.Prime]

def HasWeight {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] (ρ : Gal(Ω/k) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) : Prop :=
  ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, ∃ P : Polynomial ℤ,
    (∀ α ∈ P.aroots ℂ, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
    ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ σ ∈ 𝔓.inertia Gal(Ω/k), ρ σ = 1) ∧
      ∀ σ : Gal(Ω/k), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = P.map (Int.castRingHom (PadicAlgCl ℓ))

def IsSemisimplification {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ ρ' : Γ →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  Continuous ρ' ∧ (∀ g, (ρ' g).val.charpoly = (ρ g).val.charpoly) ∧
    ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ' g).val *ᵥ v ∈ W) →
      ∃ W' : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W', (ρ' g).val *ᵥ v ∈ W') ∧ IsCompl W W'

end

variable {p : ℕ} [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))

def HasDegree (j : ℕ) (g : Gal(PadicAlgCl p/F)) : Prop := ∀ z : PadicAlgCl p, ‖z‖ ≤ 1 → ‖g⁻¹ z - z ^ p ^ j‖ < 1

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
