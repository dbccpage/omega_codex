import Gln.Reciprocity.FontaineMazur.Gaussian.DigitLimitCone
import Gln.Reciprocity.FontaineMazur.Model.Places
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth

noncomputable section

open NumberField IsDedekindDomain CatZeroCone EuclideanCone ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {ξ η : Cone X} {h : ℝ} {p : ℕ}

def HasHeight (ξ : Cone X) : Prop := ∃ h, HeightAtMost ξ h

theorem HeightAtMost.hasHeight (hξ : HeightAtMost ξ h) : HasHeight ξ := ⟨h, hξ⟩

protected theorem HasHeight.zero : HasHeight (0 : Cone X) := ⟨_, .zero⟩

protected theorem HasHeight.smul (c : ℝ≥0) : HasHeight ξ → HasHeight (c • ξ)
  | ⟨_, h⟩ => ⟨_, h.smul c⟩

protected theorem HasHeight.coneAdd : HasHeight ξ → HasHeight η → HasHeight (ξ ∔ η)
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, h.coneAdd k⟩

structure Realises (E : Bundle Λ) (V : FieldDepths P F) (X : FiltrationCone F) where
  point : Cone X → RealFiltration E.Sub
  isGaussian : ∀ {ξ}, HasHeight ξ → (point ξ).IsGaussian
  inner_eq : ∀ {ξ η}, HasHeight ξ → HasHeight η → ⟪point ξ, point η⟫ = ⟪ξ, η⟫
  pairing_eq : ∀ {ξ η}, HasHeight ξ → HasHeight η → ∀ 𝔭,
    FontaineMazurTheory.pairing (V 𝔭) (point ξ) (point η) = 𝔭.normalizedLogNorm * (pairing 𝔭).pair ξ η
  stepHtLE : ∀ {ξ h}, HeightAtMost ξ h → StepHtLE (point ξ) h

theorem exists_residuePoint (hp : p.Prime) {𝔭 : HeightOneSpectrum (𝓞 F)} (mem : 𝔭 ∈ primeSupport (p : 𝓞 F)) :
    ∃ v : ResiduePoint (𝓞 F), v.p = p ∧ v.ideal = 𝔭 ∧ ram v = 𝔭.nnord p := by
  obtain ⟨v, rfl⟩ : ∃ v : ResiduePoint (𝓞 F), v.ideal = 𝔭 := ⟨_, 𝔭.ideal_point⟩
  have zero := (v.ideal.natCast_le_ord_algebraMap_iff (K := F) (n := 1) (Nat.cast_ne_zero.2 hp.ne_zero)).1
    ((v.ideal.ord_algebraMap_nonneg _).lt_of_ne' (mem_primeSupport.1 mem))
  obtain rfl : v.p = p := (Nat.prime_dvd_prime_iff_eq v.prime.out hp).1 (by
    simpa [ResiduePoint.ideal, CharP.cast_eq_zero_iff _ v.p] using zero)
  exact ⟨v, rfl, rfl, NNReal.eq (coe_ram v)⟩

namespace Realises

variable {E : Bundle Λ} {V : FieldDepths P F} (R : Realises E V X)

theorem norm_eq (hξ : HasHeight ξ) : ‖R.point ξ‖ = ‖ξ‖ := by
  rw [← sq_eq_sq₀ (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _), ← EuclideanCone.inner_self,
    R.inner_eq hξ hξ, EuclideanCone.inner_self]

theorem dist_eq (hξ : HasHeight ξ) (hη : HasHeight η) : dist (R.point ξ) (R.point η) = dist ξ η := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanCone.dist_sq_eq, EuclideanCone.dist_sq_eq,
    R.inner_eq hξ hη, R.norm_eq hξ, R.norm_eq hη]

@[simp] theorem map_zero : R.point 0 = 0 :=
  EuclideanCone.norm_eq_zero.1 ((R.norm_eq .zero).trans EuclideanCone.norm_zero)

theorem map_smul (hξ : HasHeight ξ) (c : ℝ≥0) : R.point (c • ξ) = c • R.point ξ := by
  apply eq_of_norm_sq_add_norm_sq_le_two_mul_inner
  simp only [EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, R.norm_eq hξ, R.norm_eq (hξ.smul c),
    R.inner_eq (hξ.smul c) hξ, EuclideanCone.inner_smul_left, EuclideanCone.inner_self]
  linarith

theorem map_coneAdd (hξ : HasHeight ξ) (hη : HasHeight η) : R.point (ξ ∔ η) = R.point ξ ∔ R.point η := by
  apply eq_coneAdd_of_norm_sq_add_le_inner
  simp only [R.norm_eq, R.inner_eq, hξ, hη, hξ.coneAdd hη]
  linarith [norm_coneAdd_sq ξ η, norm_coneAdd_sq_eq_inner_add_inner ξ η]

theorem isOpposite (hξ : HasHeight ξ) (hη : HasHeight η) (h : IsOpposite ξ η) :
    IsOpposite (R.point ξ) (R.point η) := by
  rw [IsOpposite, ← R.map_coneAdd hξ hη, h, R.map_zero]

def cone : Set (RealFiltration E.Sub) := R.point '' {ξ | HasHeight ξ}

theorem mem_cone (hξ : HasHeight ξ) : R.point ξ ∈ R.cone := ⟨ξ, hξ, rfl⟩

theorem isSubcone : IsSubcone R.cone where
  zero_mem := ⟨0, .zero, R.map_zero⟩
  smul_mem := by rintro c _ ⟨ξ, hξ, rfl⟩; exact ⟨_, HasHeight.smul c hξ, R.map_smul hξ c⟩
  coneAdd_mem := by
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩; exact ⟨_, HasHeight.coneAdd hξ hη, R.map_coneAdd hξ hη⟩

theorem isGaussian_of_mem : ∀ x ∈ R.cone, x.IsGaussian := by
  rintro _ ⟨ξ, hξ, rfl⟩; exact R.isGaussian hξ

theorem isFlat {K : Set (Cone X)} (flat : IsFlat K) : IsFlat (R.point '' {ξ ∈ K | HasHeight ξ}) where
  zero_mem := ⟨0, ⟨flat.zero_mem, .zero⟩, R.map_zero⟩
  coneAdd_mem := by
    rintro _ _ ⟨ξ, hξ, rfl⟩ ⟨η, hη, rfl⟩
    exact ⟨_, ⟨flat.coneAdd_mem hξ.1 hη.1, hξ.2.coneAdd hη.2⟩, R.map_coneAdd hξ.2 hη.2⟩
  subset_commutant := by
    rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
    rw [← R.map_coneAdd hξ.2 hη.2, R.inner_eq hζ.2 (hξ.2.coneAdd hη.2), R.inner_eq hζ.2 hξ.2,
      R.inner_eq hζ.2 hη.2, flat.subset_commutant hζ.1 hξ.1 hη.1]

theorem degGE [E.IsNeutral] (hξ : HeightAtMost ξ h) (a : ℝ) :
    ((R.point ξ).step a).DegGE (-(h * gaussianPDFReal 0 (‖R.point ξ‖ ^ 2).toNNReal a)) :=
  (stepHtLE_iff_of_isGaussian (R.isGaussian ⟨h, hξ⟩) hξ.nonneg).1 (R.stepHtLE hξ) a

variable (hξ : HasHeight ξ) (hη : HasHeight η) (hp : p.Prime)
include hξ hη hp

theorem pairing_prime : FontaineMazurTheory.pairing (P p) (R.point ξ) (R.point η) =
    ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), 𝔭.normalizedLogNorm * (pairing 𝔭).pair ξ (𝔭.nnord p • η) := by
  have sum : ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), (𝔭.nnord p : ℝ) • V 𝔭 = P p := V.sum_eq hp
  rw [← sum, pairing_sum_depth (fun 𝔭 _ => smul_nonneg (NNReal.coe_nonneg _) (V.nonneg 𝔭))]
  · refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    rw [← pairing_smul_right (V.nonneg 𝔭), ← R.map_smul hη, R.pairing_eq hξ (hη.smul _)]
  · intro 𝔭 _ 𝔮 _ ne
    exact Depth.smul_inf_smul_eq_zero (V.disjoint ne) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

theorem congruentMod (same : Congruent p ξ η) : CongruentMod (P p) (R.point ξ) (R.point η) := by
  have eq {ζ} (hζ : HasHeight ζ) :
      FontaineMazurTheory.pairing (P p) (R.point ζ) (R.point ξ) = FontaineMazurTheory.pairing (P p) (R.point ζ) (R.point η) := by
    rw [R.pairing_prime hζ hξ hp, R.pairing_prime hζ hη hp]
    refine Finset.sum_congr rfl fun 𝔭 mem => ?_
    obtain ⟨v, hv, rfl, e⟩ := exists_residuePoint hp mem
    rw [← e, same v hv]
  have other := defect_nonneg (P.nonneg p) (R.point η) (R.point ξ)
  rw [defect, eq hη, pairing_self (P.nonneg p)] at other
  rw [congruentMod_iff_defect (P.nonneg p), defect, ← eq hξ, pairing_self (P.nonneg p)]
  linarith

theorem pairing_le (apart : Apart p ξ η) :
    FontaineMazurTheory.pairing (P p) (R.point ξ) (R.point η) ≤ size (P p) * ⟪R.point ξ, R.point η⟫ := by
  have sum : ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), (𝔭.nnord p : ℝ) • V 𝔭 = P p := V.sum_eq hp
  rw [R.pairing_prime hξ hη hp, R.inner_eq hξ hη, ← sum, size_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun 𝔭 mem => ?_
  obtain ⟨v, hv, rfl, -⟩ := exists_residuePoint hp mem
  rw [size_smul, ← V.size_eq, mul_comm _ (size _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (apart v hv _) (size_nonneg (V.nonneg _))

end Realises

end FontaineMazurTheory.Gaussian
