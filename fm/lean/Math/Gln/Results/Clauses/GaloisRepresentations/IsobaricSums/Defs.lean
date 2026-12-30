import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Statement
import Gln.Reciprocity.LocalLanglands.Compatibility.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (A : AutomorphicTensorProduct.Isob F)

structure IsGeometric : Prop where
  continuous : Continuous ρ
  ramified : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite
  deRham : FontaineMazurTheory.IsDeRham ρ

def IsSemisimple {G E : Type} [Group G] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E) : Prop :=
  ∀ W : Submodule E (Fin n → E), (∀ g, ∀ v ∈ W, (τ g).val *ᵥ v ∈ W) →
    ∃ W' : Submodule E (Fin n → E), (∀ g, ∀ v ∈ W', (τ g).val *ᵥ v ∈ W') ∧ IsCompl W W'

def IsIrreducible {G E : Type} [Group G] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E) : Prop :=
  0 < n ∧ ∀ W : Submodule E (Fin n → E), (∀ g, ∀ v ∈ W, (τ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

def IsLAlgebraic : Prop := ∀ π ∈ A, ReciprocityAllWeights.GaloisAwayFromEll.IsLAlgebraic π.f

def Matches : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧
    ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((ρ g⁻¹).val.charpoly.map σ.toRingHom).roots = AutomorphicTensorProduct.satI A v

structure IsExact (wt : AutomorphicTensorProduct.CF F → ℤ) : Prop where
  rank : AutomorphicTensorProduct.rank A = r
  tempered : ∀ π ∈ A, ∃ (π₀ : AutomorphicRepresentationsGL.Cusp F (Fin π.rk)) (h : 0 < π.rk ∧ π₀.Unitary),
    π₀.1 = π.f.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ ((wt π : ℂ) / 2)) ∧ TotallyRealAndCMFunctoriality.Tempered (⟨⟨π.rk, π₀⟩, h⟩ : AutomorphicRepresentationsGL.UC F)
  finite : ∀ v : HeightOneSpectrum (𝓞 F), (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧
    ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A
  weights : ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∃! h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h) ∧ ∀ h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h →
    ∃ a : AutomorphicTensorProduct.CF F → Multiset ℤ, h = A.bind a ∧ ∀ π ∈ A,
      π.f.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = (a π).map fun b => (wt π - 2 * b, -(wt π : ℂ) / 2)
  sign : ∀ (v : AutomorphicRepresentationsGL.RP F) (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v.1 →
    ComplexEmbedding.IsConj e c → σ (R c).val.trace = (A.map fun π => Complex.I ^ wt π * ((π.f.parR v).map traceOfJ).sum).sum
  summands : ∃ τ : ∀ π : AutomorphicTensorProduct.CF F, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin π.rk) (PadicAlgCl ℓ),
    (∀ π ∈ A, IsIrreducible (τ π) ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ (τ π) π.f (wt π) ∧ ReciprocityAllWeights.LocalGlobalCompatibility.UnramifiedAway σ (τ π) π.f ∧ ReciprocityAllWeights.LocalGlobalCompatibility.CrystallineAbove σ (τ π) π.f) ∧
    ∀ g, (R g).val.charpoly = (A.map fun π => (τ π g).val.charpoly).prod

end MainClauses.ArithmeticGeometry
