import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Defs
import Gln.Reciprocity.FontaineMazur.SatoTate.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)

def St_galois : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F),
  (∀ v, Ideal.absNorm (plE σ v).asIdeal = Ideal.absNorm v.asIdeal ∧ ∀ n : ℕ, (n : 𝓞 k) ∈ (plE σ v).asIdeal ↔ (n : 𝓞 F) ∈ v.asIdeal) ∧
  (∀ (K : Type) [Group K] [TopologicalSpace K] (x : HeightOneSpectrum (𝓞 k) → K), FontaineMazurTheory.SatoTate.IsEquidistributed x → FontaineMazurTheory.SatoTate.IsEquidistributed (x ∘ plE σ)) ∧
  (∀ θ, Model.IsTransport σ θ → ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    (∀ w m, IsTateMultiplicity ρ w m ↔ MainClauses.ArithmeticGeometry.IsTateMultiplicity (ρ.comp θ.toMonoidHom) w m) ∧ ∀ ι, FontaineMazurTheory.SatoTate.Law ι (ρ.comp θ.toMonoidHom) → FontaineMazurTheory.SatoTate.Law ι ρ) ∧
  (∃ θ, IsChart σ θ) ∧ ∀ θ, IsChart σ θ → (∀ c : Qb ≃ₐ[k] AlgebraicClosure k, Model.IsTransport σ (c.autCongr.symm.trans θ)) ∧
    (∀ (v : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∃ 𝔔 : Ideal (𝓞 Qb), 𝔔.IsMaximal ∧ 𝔔.LiesOver (plE σ v).asIdeal ∧
      ∀ (g : Gal(Qb/k)) (n : ℕ), (∀ x : 𝓞 (AlgebraicClosure F), θ g • x - x ^ n ∈ 𝔓) ↔ ∀ y : 𝓞 Qb, g • y - y ^ n ∈ 𝔔) ∧
    ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      (Continuous ρ ↔ Continuous (ρ.comp θ.toMonoidHom)) ∧
      (∀ ι w, IsPure ι ρ w ↔ MainClauses.ArithmeticGeometry.IsPure ι (ρ.comp θ.toMonoidHom) w) ∧
      (∀ m ρ', IsTwist ρ m ρ' ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m (ρ.comp θ.toMonoidHom) (ρ'.comp θ.toMonoidHom)) ∧
      (∀ v P, Etale.HasPolynomial ρ v P ↔ Etale.HasPolynomial (ρ.comp θ.toMonoidHom) (plE σ v) P) ∧
      ∀ ι D w, MainClauses.ArithmeticGeometry.IsSerreFactors ι (ρ.comp θ.toMonoidHom) (Factors.along D σ) w ↔ IsIntrinsic ι ρ D w ∧ IsFiniteAlong ι D σ (ρ.comp θ.toMonoidHom)

def St_factors : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F),
  Function.Bijective (fun D : Factors F => D.along σ) ∧ ∀ (D : Factors F) (w : ℤ),
    (D.Symmetric w → (D.along σ).gamma w = D.gamma w ∧ (D.along σ).epsInf w = D.epsInf w ∧
      ∀ T C η Λ, MainClauses.ArithmeticGeometry.IsCompleted (D.along σ) w T C η Λ ↔ IsCompleted D w T C η Λ) ∧
    ∀ m n, Growth.OfFactors Growth.IsModerate (D.along σ) w m n → Growth.OfFactors Growth.IsSelberg (D.along σ) w m n →
      IsAnalytic (fun v z => D.linv v (z + w / 2)) m n

def St_geometry : Prop := St_galois → ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F) (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ),
  (IsVariety d f → IsVariety d (toModel f σ)) ∧ (∀ v, HasGoodReduction d f v ↔ Etale.HasGoodReduction d (toModel f σ) (plE σ v)) ∧
  (∀ (n : ℕ) (e : X ⟶ Space F n), IsClosedImmersion e → e ≫ Space.π F n = f → ∃ e' : X ⟶ Space k n, IsClosedImmersion e' ∧ e' ≫ Space.π k n = toModel f σ ∧
    ∀ τ : F →+* ℂ, Hodge.cone e' (τ.comp σ.toRingHom) = Hodge.cone e τ) ∧
  (∀ θ, IsChart σ θ → ∀ (ℓ r i : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    IsCohomology f i ρ ↔ IsCohomology (toModel f σ) i (ρ.comp θ.toMonoidHom)) ∧
  ∀ b P, Etale.IsWeilSystem d (toModel f σ) b P → IsWeilSystem d f b fun i v => P i (plE σ v)

end MainClauses.ArithmeticGeometry.Field
