import Gln.Reciprocity.FontaineMazur.Ground.Depth
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.SlopeInequalityForBoxes
import Gln.ForMathlib.NumberField.Order

noncomputable section

open NumberField IsDedekindDomain

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

structure FieldDepths (P : PrimeDepths Λ) (F : Type) [Field F] [NumberField F] where
  toFun : HeightOneSpectrum (𝓞 F) → Λ
  nonneg : ∀ 𝔭, 0 ≤ toFun 𝔭
  size_eq : ∀ 𝔭, size (toFun 𝔭) = 𝔭.normalizedLogNorm
  disjoint : ∀ {𝔭 𝔮}, 𝔭 ≠ 𝔮 → toFun 𝔭 ⊓ toFun 𝔮 = 0
  sum_eq : ∀ {p : ℕ}, p.Prime → ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), (𝔭.ord (p : F) : ℝ) • toFun 𝔭 = P p

variable {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]

instance : CoeFun (FieldDepths P F) fun _ => HeightOneSpectrum (𝓞 F) → Λ := ⟨FieldDepths.toFun⟩

attribute [coe] FieldDepths.toFun

@[simps] def FieldDepths.map (V : FieldDepths P F) (φ : DepthHom Λ Λ') : FieldDepths (P.map φ) F where
  toFun 𝔭 := φ (V 𝔭)
  nonneg 𝔭 := φ.nonneg (V.nonneg 𝔭)
  size_eq 𝔭 := by rw [φ.size_map, V.size_eq]
  disjoint h := by rw [← map_inf, V.disjoint h, map_zero]
  sum_eq h := by simp [← V.sum_eq h]

variable (Λ) in
structure Places where
  primes : PrimeDepths Λ
  field : ∀ {F : Type} [Field F] [NumberField F], (F →+* AlgebraicClosure ℚ) → FieldDepths primes F
  field_comp : ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (σ : F →+* AlgebraicClosure ℚ) (𝔭 : HeightOneSpectrum (𝓞 K)), field (σ.comp (algebraMap K F)) 𝔭 =
      ∑ 𝔓 ∈ (𝔭.finite_setOf_under_eq F).toFinset, (𝔓.asIdeal.ramificationIdx (𝓞 K) : ℝ) • field σ 𝔓

@[simps] def Places.map (V : Places Λ) (φ : DepthHom Λ Λ') : Places Λ' where
  primes := V.primes.map φ
  field σ := (V.field σ).map φ
  field_comp σ 𝔭 := by simp only [FieldDepths.map_toFun, V.field_comp, map_sum, map_smul]

end FontaineMazurTheory
