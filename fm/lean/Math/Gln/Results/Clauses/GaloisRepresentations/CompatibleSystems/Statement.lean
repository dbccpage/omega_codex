import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Filter

namespace MainClauses.ArithmeticGeometry

structure CompatibleSystem (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) where
  E : IntermediateField ℚ ℂ
  S : Finset (HeightOneSpectrum (𝓞 F))
  P : HeightOneSpectrum (𝓞 F) → ℂ[X]
  W : ∀ v : HeightOneSpectrum (𝓞 F), WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P ℂ r
  H : (F →+* ℂ) → Multiset ℤ
  t : AutomorphicRepresentationsGL.RP F → ℂ
  finite : FiniteDimensional ℚ E
  realOrCM : IsTotallyReal E ∨ IsCMField E
  rational : ∀ v ∉ S, ∀ n, (P v).coeff n ∈ E
  frobeniusSemisimple : ∀ v, (W v).IsFrobeniusSemisimple
  unramified : ∀ v, v ∉ S ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne (W v)
  polynomial : ∀ v ∉ S, ∀ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ((W v).ρ Φ).charpoly = P v

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (𝒮 : CompatibleSystem F r) (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)
  (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

def CompatibleSystem.HasPolynomials : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
      (ρ g⁻¹).val.charpoly.map σ.toRingHom = 𝒮.P v

structure CompatibleSystem.IsMember : Prop where
  geometric : IsGeometric ρ
  semisimple : IsSemisimple ρ
  polynomials : 𝒮.HasPolynomials σ ρ
  away : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    (v ∉ 𝒮.S ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), ρ (i.autCongr g) = 1) ∧ (v ∉ 𝒮.S → ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → (ρ (i.autCongr g⁻¹)).val.charpoly.map σ.toRingHom = 𝒮.P v)
  above : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
    (∀ z : 𝓞 F, z ∈ v.asIdeal ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1) → (v ∉ 𝒮.S ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline (ρ.comp i.autCongr.toMonoidHom) e)
  weilDeligne : ∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V) ∧
    ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → (V.map σ.toRingHom).Iso (𝒮.W v)
  weights : ∀ (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) h,
    ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (ρ.comp i.autCongr.toMonoidHom) e h ↔ h = 𝒮.H (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))
  sign : ∀ (v : AutomorphicRepresentationsGL.RP F) (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v.1 →
    ComplexEmbedding.IsConj e c → σ (ρ (i.autCongr c)).val.trace = 𝒮.t v

def CompatibleSystems : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric ρ → IsSemisimple ρ →
    ∃ 𝒮 : CompatibleSystem F r, 𝒮.IsMember i σ ρ ∧
      (IsIrreducible ρ → ∃ w : ℤ, ∀ v ∉ 𝒮.S, ∀ z ∈ (𝒮.P v).roots, ∀ γ : ℂ ≃+* ℂ, ‖γ z‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ),
      ∃ ρ₁, 𝒮.IsMember i σ₁ ρ₁ ∧ (IsIrreducible ρ₁ ↔ IsIrreducible ρ) ∧
        ∀ ρ₂ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), Continuous ρ₂ → IsSemisimple ρ₂ →
          (𝒮.HasPolynomials σ₁ ρ₂ ↔ ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic ρ₁ ρ₂)

end MainClauses.ArithmeticGeometry
