import Gln.Reciprocity.FontaineMazur.ClassicalTheorems.EllipticCurves
import Gln.AbelianVarieties.EllipticCurves.ExtensionFieldPoints

noncomputable section

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

def IsTateRep (W : WeierstrassCurve K) (ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : Prop :=
  ∃ b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ Pt W (AlgebraicClosure K), Inputs.IsTateBasis b ∧
    ∀ (σ : Gal(AlgebraicClosure K/K)) n v, ptMap W (σ : _ →ₐ[K] _) (b n v) = b n (ρ σ *ᵥ v)

def cohomology {G : Type} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : G →* GL (Fin 2) (PadicAlgCl ℓ) :=
  MonoidHom.toHomUnits
    { toFun σ := ((ρ σ⁻¹).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)))ᵀ
      map_one' := by simp
      map_mul' σ τ := by rw [_root_.mul_inv_rev, _root_.map_mul, Matrix.map_mul, transpose_mul] }

theorem cohomology_apply {G : Type} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (σ : G) :
    (cohomology ρ σ).val = ((ρ σ⁻¹).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)))ᵀ := rfl

def IsOver (R : Type) [CommRing R] [Algebra R K] (A : ValuationSubring (AlgebraicClosure K)) : Prop :=
  ∀ x : K, algebraMap K (AlgebraicClosure K) x ∈ A ↔ x ∈ (algebraMap R K).range

def ActsAsPower (A : ValuationSubring (AlgebraicClosure K)) (σ : Gal(AlgebraicClosure K/K)) (n : ℕ) : Prop :=
  ∀ x ∈ A, A.valuation (σ x - x ^ n) < 1

variable [NumberField K] (W : WeierstrassCurve K) (𝔭 : HeightOneSpectrum (𝓞 K))

def factor : ℤ[X] := (W.baseChange (𝔭.adicCompletion K)).localPolynomial (𝔭.adicCompletionIntegers K)

def traceAt : ℤ := -(factor W 𝔭).coeff 1

def IsGood : Prop := factor W 𝔭 = 1 - C (traceAt W 𝔭) * X + C (Ideal.absNorm 𝔭.asIdeal : ℤ) * X ^ 2

end FontaineMazurTheory.Elliptic
