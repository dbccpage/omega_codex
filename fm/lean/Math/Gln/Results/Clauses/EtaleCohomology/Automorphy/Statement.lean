import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.HomogeneousCoordinates
import Gln.Reciprocity.FontaineMazur.Automorphy.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.Defs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Polynomial Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Etale

section

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

def HasHasseWeil (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) : Prop :=
  ∃ (Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]) (β : Multiset ℂ) (μ : Multiset ℕ) (N m : ℕ) (ε : ℂ) (ξ : ℂ → ℂ),
    (∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)),
      𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      FontaineMazurTheory.HasCharpolyOn (ρ σ⁻¹).val (FontaineMazurTheory.fixedVectors ρ (𝔓.inertia Gal(AlgebraicClosure F/F))) (Q 𝔭)) ∧
    (β.card ≤ r * Module.finrank ℚ F ∧ ∀ α ∈ β, ‖α‖ ≤ 1) ∧
    (μ.card = r * Module.finrank ℚ F ∧ ∀ k ∈ μ, k ≤ w + 2 ∧ k % 2 = w % 2) ∧ 0 < N ∧ ‖ε‖ = 1 ∧
    Differentiable ℂ ξ ∧
    (∀ s : ℂ, 1 < s.re → ∃ L : ℂ, HasProd
      (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∉ 𝔭.asIdeal} => (((Q 𝔭.1).map ι).roots.map fun α =>
        (1 - α * (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod) L ∧
      ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Complex.Gammaℝ (s + (k : ℂ) / 2)).prod *
        (β.map fun α => (1 - α * (ℓ : ℂ) ^ (-s))⁻¹).prod * L) ∧
    (∀ s : ℂ, ξ s = ε * conj (ξ (1 - conj s))) ∧
    (∀ s : ℂ, ξ s = 0 → s.re = 1 / 2) ∧
    FontaineMazurTheory.HasTateMultiplicity ρ w m

def HasPolynomial {Ω : Type} [Field Ω] [Algebra F Ω] (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)) (v : HeightOneSpectrum (𝓞 F)) (P : ℤ[X]) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → (∀ σ ∈ 𝔓.inertia Gal(Ω/F), ρ σ = 1) ∧
    ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → (ρ σ⁻¹).val.charpoly = P.map (Int.castRingHom (PadicAlgCl ℓ))

def IsFormOf (π : RamanujanSelberg.RealIsobaricSum F) (P : HeightOneSpectrum (𝓞 F) → ℤ[X]) (w : ℕ) : Prop :=
  π.Unitary ∧ (∀ j, RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces (π.f j)) ∧
    ∀ᶠ v in cofinite, π.HasIsobaricSatakeParameters v (((P v).aroots ℂ).map fun α : ℂ => α / ((Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ))

end

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} (d : ℕ) (f : X ⟶ Spec (.of k))

def IsModelAt (v : HeightOneSpectrum (𝓞 k)) {Y : Scheme.{0}} (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) : Prop :=
  IsVariety d f₀ ∧ ∃ p : X ⟶ Y, IsPullback p f f₀ (Spec.map (CommRingCat.ofHom (UnitarySimilitudeShimura.LocalizedIntegers.toK v)))

def HasGoodReduction (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))), IsModelAt d f v f₀

def IsIntegralModel {Y : Scheme.{0}} {n : ℕ} (e : Y ⟶ Space (𝓞 k) n) : Prop :=
  IsClosedImmersion e ∧ ∃ p : X ⟶ Y, IsPullback p f (e ≫ Space.π (𝓞 k) n) (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) k)))

structure IsWeilSystem (b : ℕ → ℕ) (P : ℕ → HeightOneSpectrum (𝓞 k) → ℤ[X]) : Prop where
  good : ∀ᶠ v in cofinite, HasGoodReduction d f v
  cohomology (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : ∃ ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin (b i)) (PadicAlgCl ℓ), IsCohomology f i ρ
  independent (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) : IsCohomology f i ρ →
    r = b i ∧ Continuous ρ ∧ ∀ v, HasGoodReduction d f v → (ℓ : 𝓞 k) ∉ v.asIdeal → HasPolynomial ρ v (P i v)
  above (i : ℕ) : 2 * d < i → b i = 0
  monic (i v) : HasGoodReduction d f v → (P i v).Monic ∧ (P i v).natDegree = b i
  pure (i v) : HasGoodReduction d f v → ∀ α ∈ (P i v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((i : ℝ) / 2)
  dual (i j v) : HasGoodReduction d f v → i + j = 2 * d → (P j v).aroots ℂ = ((P i v).aroots ℂ).map ((Ideal.absNorm v.asIdeal : ℂ) ^ d / ·)
  count (v) (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) : IsModelAt d f v f₀ →
    ∀ m, Counts d f₀ (IsLocalRing.residue _) (fun i => (P i v).aroots ℂ) m
  model : ∃ (Y : Scheme.{0}) (n : ℕ) (e : Y ⟶ Space (𝓞 k) n), IsIntegralModel f e
  trace (Y : Scheme.{0}) (n : ℕ) (e : Y ⟶ Space (𝓞 k) n) : IsIntegralModel f e → ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
    ∀ (K : Type) [Field K] (φ : 𝓞 k →+* K) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card K = Ideal.absNorm v.asIdeal ^ m →
      (Nat.card (Points (e ≫ Space.π (𝓞 k) n) φ) : ℂ) = alternating d (fun i => (P i v).aroots ℂ) m ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (H : ∀ i, Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin (b i)) (PadicAlgCl ℓ)), (ℓ : 𝓞 k) ∉ v.asIdeal → (∀ i, IsCohomology f i (H i)) →
        ∀ (𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)) (σ : Gal(CharactersWithLocalConditions.Qb/k)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
          (∀ x : 𝓞 CharactersWithLocalConditions.Qb, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
          (Nat.card (Points (e ≫ Space.π (𝓞 k) n) φ) : PadicAlgCl ℓ) = ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * (H i (σ⁻¹ ^ m)).val.trace

end

def WeilConjectures : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P

def HasseWeil : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    (∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
    Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ Nonempty (PadicAlgCl ℓ →+* ℂ) ∧
    ∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ →
      ∀ (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (ι : PadicAlgCl ℓ →+* ℂ), HasHasseWeil ι (ρ.comp c.autCongr.symm.toMonoidHom) i

def Automorphy : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ) (b P), IsWeilSystem d f b P → ∀ i : ℕ,
    (∃ π : RamanujanSelberg.RealIsobaricSum k, IsFormOf π (P i) i) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ →
      ∃ π : RamanujanSelberg.RealIsobaricSum k, IsFormOf π (P i) i ∧ (π.r = 1 ↔ 0 < r ∧ ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
        (∀ σ, ∀ x ∈ W, (ρ σ).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)

def Result : Prop := WeilConjectures ∧ HasseWeil ∧ Automorphy

end MainClauses.ArithmeticGeometry.Etale
