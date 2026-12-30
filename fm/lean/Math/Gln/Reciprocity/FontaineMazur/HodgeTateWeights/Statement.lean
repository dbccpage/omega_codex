import Gln.Reciprocity.FontaineMazur.DeRham.Statement

open NumberField IsDedekindDomain Matrix Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory

def HasSignedWeights {ℓ r : ℕ} [Fact ℓ.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (e : Ω →+* PadicAlgCl ℓ) (h : Multiset ℤ) : Prop :=
  ∃ (x : Module.Basis (Fin r) ℂ_[ℓ] (Fin r → ℂ_[ℓ])) (a : Fin r → ℤ), Finset.univ.val.map a = h ∧
    ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ σ : Gal(Ω/F), (∀ y, e (σ y) = g (e y)) ∧ ∀ j,
      (ρ σ).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ (fun i => UniformSpace.Completion.map g (x j i)) =
        (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val)⁻¹ ^ a j • x j

def realOrCMPart (F : Type) [Field F] [NumberField F] : Set F := {x | ∃ K : Subfield F, (IsTotallyReal K ∨ IsCMField K) ∧ x ∈ K}

def HodgeTateWeightsDescend : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    0 < r → (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ σ, ∀ v ∈ W, (ρ σ).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ ≠ 1}.Finite →
    IsDeRham ρ →
    ∃ (w : ℤ) (h : (F →+* PadicAlgCl ℓ) → Multiset ℤ),
      (∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in .cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          ∀ α ∈ (ρ σ⁻¹).val.charpoly.roots, ∀ ι : PadicAlgCl ℓ →+* ℂ, ‖ι α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      (∀ (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (k : Multiset ℤ), HasSignedWeights ρ e k ↔ k = h (e.comp (algebraMap F _))) ∧
      (∀ e e' : F →+* PadicAlgCl ℓ, (∀ x ∈ realOrCMPart F, e' x = e x) → h e' = h e) ∧
      ∀ (e e' : F →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ), (∀ x ∈ realOrCMPart F, ι (e' x) = conj (ι (e x))) → h e' = (h e).map (w - ·)

end FontaineMazurTheory
