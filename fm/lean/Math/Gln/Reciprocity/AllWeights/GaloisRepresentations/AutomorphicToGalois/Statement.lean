import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements

open NumberField IsDedekindDomain Polynomial Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.GaloisAwayFromEll

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (σ : PadicAlgCl ℓ ≃+* ℂ)
  (ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r))

structure IsIrreducibleGeometric : Prop where
  continuous : Continuous ρ
  irreducible : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
  ramified : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite
  deRham : FontaineMazurTheory.IsDeRham ρ

def Isomorphic : Prop := ∃ T : GL (Fin r) (PadicAlgCl ℓ), ∀ g, ρ₁ g = T * ρ g * T⁻¹

def IsLAlgebraic : Prop := ∀ e : F →+* ℂ, ∀ z ∈ P.inf e, ∃ a : ℤ, z = a

def Matches : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧
    ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((ρ g⁻¹).val.charpoly.map σ.toRingHom).roots = AutomorphicRepresentationsGL.ms α

def IsCompatible : Prop :=
  ∃ (m w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (π₀ : AutomorphicRepresentationsGL.Cusp F (Fin r)) (h : 0 < r ∧ π₀.Unitary),
    let π : AutomorphicRepresentationsGL.UC F := ⟨⟨r, π₀⟩, h⟩
    (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
    P.1 = π₀.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ ((m : ℂ) - w / 2)) ∧
    TotallyRealAndCMFunctoriality.Tempered π ∧
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → MatchesAway σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → MatchesAbove σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
    IsAlgebraicAtInfinity σ.toRingHom ρ' w π ∧ MatchesWeights σ.toRingHom ρ' w π

variable (r) in
structure ReciprocityFor : Prop where
  components : ∀ P : AutomorphicRepresentationsGL.Cusp F (Fin r), (∀ v, P.IsLoc v (P.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) P.1 (P.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) P.1 (P.parC v)
  galois : ∀ P : AutomorphicRepresentationsGL.Cusp F (Fin r), IsLAlgebraic P → ∃ ρ, IsIrreducibleGeometric ρ ∧ Matches σ ρ P
  automorphic : ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ), IsIrreducibleGeometric ρ → ∃ P, IsLAlgebraic P ∧ Matches σ ρ P
  form_unique : ∀ (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) P P₁, Matches σ ρ P → Matches σ ρ P₁ → P = P₁
  representation_unique : ∀ (ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) P, IsIrreducibleGeometric ρ → Continuous ρ₁ →
    Matches σ ρ P → (Matches σ ρ₁ P ↔ Isomorphic ρ ρ₁)
  compatible : ∀ (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) P, IsIrreducibleGeometric ρ → Matches σ ρ P → IsCompatible i σ ρ P

end

def Reciprocity : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ),
    0 < r → ReciprocityFor r i σ

end ReciprocityAllWeights.GaloisAwayFromEll
