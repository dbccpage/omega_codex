import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.WeierstrassPreparation
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.SpectralNorm

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
abbrev Frac : Type := FractionRing (Tate p)
variable (p) in
abbrev TateFractionAlgebraicClosure : Type := AlgebraicClosure (Frac p)
variable (p) in
def TateIntegralClosure₂ : Type := integralClosure (Tate p) (TateFractionAlgebraicClosure p)

namespace TateIntegralClosure₂

instance commRing : CommRing (TateIntegralClosure₂ p) := inferInstanceAs (CommRing (integralClosure (Tate p) (TateFractionAlgebraicClosure p)))
instance : Algebra (Tate p) (TateIntegralClosure₂ p) := inferInstanceAs (Algebra (Tate p) (integralClosure (Tate p) (TateFractionAlgebraicClosure p)))
instance : Algebra (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p) := inferInstanceAs (Algebra (integralClosure (Tate p) (TateFractionAlgebraicClosure p)) (TateFractionAlgebraicClosure p))
instance : IsScalarTower (Tate p) (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p) := .of_algebraMap_eq fun _ => rfl
instance : IsIntegralClosure (TateIntegralClosure₂ p) (Tate p) (TateFractionAlgebraicClosure p) := inferInstanceAs (IsIntegralClosure (integralClosure (Tate p) (TateFractionAlgebraicClosure p)) _ _)
instance instIsDomain : IsDomain (TateIntegralClosure₂ p) := inferInstanceAs (IsDomain (integralClosure (Tate p) (TateFractionAlgebraicClosure p)))

variable (p) in
theorem exists_norm : ∃ N : RingNorm (TateIntegralClosure₂ p), (∀ f g, N (f + g) ≤ max (N f) (N g)) ∧ (∀ f n, N (f ^ n) = N f ^ n) ∧
    (∀ (r : Tate p) f, N (r • f) = ‖r‖ * N f) ∧
    (∀ f, N f ≤ 1 ↔ ∃ P : (Tate p)[X], P.Monic ∧ (∀ i, ‖P.coeff i‖ ≤ 1) ∧ aeval f P = 0) ∧
    ∀ f : TateIntegralClosure₂ p, ∃ (d : ℕ) (C : ℝ), ∀ y ∈ Algebra.adjoin (Tate p) {f}, ∃ r : Fin d → Tate p,
      y = ∑ i, r i • f ^ (i : ℕ) ∧ ∀ i, ‖r i‖ ≤ C * N y := by
  obtain ⟨v, add, ext⟩ := IntegralClosureNorm.exists_abs (R := Tate p) (Frac p)
  letI : NormedField (Frac p) := v.toNormedField
  haveI : IsUltrametricDist (Frac p) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm add
  exact IntegralClosureNorm.exists_norm (Frac p) (TateFractionAlgebraicClosure p) ext (TateIntegralClosure₂ p)

instance instNormedCommRing : NormedCommRing (TateIntegralClosure₂ p) := { (exists_norm p).choose.toNormedRing with mul_comm := mul_comm }
instance : NormOneClass (TateIntegralClosure₂ p) := ⟨by
  have h : ‖(1 : TateIntegralClosure₂ p) ^ 0‖ = ‖(1 : TateIntegralClosure₂ p)‖ ^ 0 := (exists_norm p).choose_spec.2.1 1 0
  rwa [pow_zero, pow_zero] at h⟩
instance : IsUltrametricDist (TateIntegralClosure₂ p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (exists_norm p).choose_spec.1
instance : NormedAlgebra ℂ_[p] (TateIntegralClosure₂ p) :=
  { ((algebraMap (Tate p) (TateIntegralClosure₂ p)).comp (algebraMap ℂ_[p] (Tate p))).toAlgebra with
    norm_smul_le := fun c f => by
      have h : ‖algebraMap ℂ_[p] (Tate p) c • f‖ = ‖algebraMap ℂ_[p] (Tate p) c‖ * ‖f‖ := (exists_norm p).choose_spec.2.2.1 _ f
      rw [norm_algebraMap', Algebra.smul_def] at h
      exact h.le }
instance : IsScalarTower ℂ_[p] (Tate p) (TateIntegralClosure₂ p) := .of_algebraMap_eq fun _ => rfl
instance : IsScalarTower ℂ_[p] (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p) := .of_algebraMap_eq fun _ => rfl

theorem norm_pow (f : TateIntegralClosure₂ p) (n : ℕ) : ‖f ^ n‖ = ‖f‖ ^ n := (exists_norm p).choose_spec.2.1 f n
theorem norm_smul (r : Tate p) (f : TateIntegralClosure₂ p) : ‖r • f‖ = ‖r‖ * ‖f‖ := (exists_norm p).choose_spec.2.2.1 r f
theorem norm_le_one_iff (f : TateIntegralClosure₂ p) : ‖f‖ ≤ 1 ↔ ∃ P : (Tate p)[X], P.Monic ∧ (∀ i, ‖P.coeff i‖ ≤ 1) ∧ aeval f P = 0 :=
  (exists_norm p).choose_spec.2.2.2.1 f
theorem norm_algebraMap (r : Tate p) : ‖algebraMap (Tate p) (TateIntegralClosure₂ p) r‖ = ‖r‖ := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
theorem exists_complete (f : TateIntegralClosure₂ p) : ∃ S : Subalgebra ℂ_[p] (TateIntegralClosure₂ p), f ∈ S ∧ IsComplete (S : Set (TateIntegralClosure₂ p)) := by
  obtain ⟨d, C, h⟩ := (exists_norm p).choose_spec.2.2.2.2 f
  let S := Algebra.adjoin (Tate p) {f}
  have mem : f ∈ S := Algebra.self_mem_adjoin_singleton _ f
  refine ⟨S.restrictScalars ℂ_[p], mem, ?_⟩
  let Φ : (Fin d → Tate p) →+ S.toSubring.toAddSubgroup :=
    { toFun := fun r => ⟨∑ i, r i • f ^ (i : ℕ), S.sum_mem fun i _ => S.smul_mem (S.pow_mem mem _) _⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun r s => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib]) }
  have iso : Continuous (algebraMap (Tate p) (TateIntegralClosure₂ p)) := (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap).continuous
  have cont : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_finset_sum _ fun i _ => ?_) _
    simp only [Algebra.smul_def]
    exact (iso.comp (continuous_apply i)).mul continuous_const
  have := IntegralClosureNorm.completeSpace_of_surj Φ cont (max C 0) fun y => by
    obtain ⟨r, e, le⟩ := h y.1 y.2
    refine ⟨r, Subtype.ext e.symm, (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))).2 fun i => ?_⟩
    exact (le i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y.1))
  exact completeSpace_coe_iff_isComplete.1 this
theorem exists_root (f : TateIntegralClosure₂ p) : ∃ v, v ^ p = f := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap _ (TateFractionAlgebraicClosure p) f) pos
  have int : IsIntegral (Tate p) z := IsIntegral.of_pow pos (hz ▸ (IsIntegralClosure.isIntegral (Tate p) (TateFractionAlgebraicClosure p) f).algebraMap)
  obtain ⟨v, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := TateIntegralClosure₂ p)).1 int
  exact ⟨v, IsIntegralClosure.algebraMap_injective (TateIntegralClosure₂ p) (Tate p) (TateFractionAlgebraicClosure p) (by rw [map_pow, hz])⟩
theorem norm_map_le {B : Type} [NormedCommRing B] [IsUltrametricDist B] (pow : ∀ (b : B) (n : ℕ), ‖b ^ n‖ = ‖b‖ ^ n) (F : TateIntegralClosure₂ p →+* B)
    (le : ∀ r : Tate p, ‖F (algebraMap _ _ r)‖ ≤ ‖r‖) (f : TateIntegralClosure₂ p) : ‖F f‖ ≤ ‖f‖ := by
  have one : ∀ g : TateIntegralClosure₂ p, ‖g‖ ≤ 1 → ‖F g‖ ≤ 1 := fun g hg => by
    obtain ⟨P, hP, hc, h0⟩ := (norm_le_one_iff g).1 hg
    refine IntegralClosureNorm.norm_root_le pow (hP.map (F.comp (algebraMap _ _))) (fun i => ?_) ?_
    · rw [coeff_map]; exact (le _).trans (hc i)
    · rw [eval_map, ← hom_eval₂, ← aeval_def, h0, map_zero]
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℂ_[p]
  refine contraction_of_isPowMul (fun b n _ => pow b n) ⟨‖c‖, one_pos.trans hc, fun g => ?_⟩ f
  change ‖F g‖ ≤ ‖c‖ * ‖g‖
  rcases eq_or_ne g 0 with rfl | ne
  · simp
  obtain ⟨d, d0, lt, -, inv⟩ := rescale_to_shell hc one_pos ne
  have e : g = algebraMap (Tate p) (TateIntegralClosure₂ p) (algebraMap ℂ_[p] _ d⁻¹) * (d • g) := by
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, inv_smul_smul₀ d0]
  calc ‖F g‖ ≤ ‖F (algebraMap (Tate p) (TateIntegralClosure₂ p) (algebraMap ℂ_[p] _ d⁻¹))‖ * ‖F (d • g)‖ := by
        conv_lhs => rw [e, map_mul]
        exact norm_mul_le _ _
    _ ≤ ‖algebraMap ℂ_[p] (Tate p) d⁻¹‖ := (mul_le_of_le_one_right (norm_nonneg _) (one _ lt.le)).trans (le _)
    _ ≤ ‖c‖ * ‖g‖ := by
        rw [norm_algebraMap', norm_inv]
        simpa using inv
theorem exists_denominator (z : TateFractionAlgebraicClosure p) : ∃ (r : Tate p) (f : TateIntegralClosure₂ p), r ≠ 0 ∧ algebraMap _ (TateFractionAlgebraicClosure p) r * z = algebraMap _ (TateFractionAlgebraicClosure p) f := by
  have alg : IsAlgebraic (Tate p) z := (IsFractionRing.isAlgebraic_iff (Tate p) (Frac p) (TateFractionAlgebraicClosure p)).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨r, ne, int⟩ := alg.exists_integral_multiple
  obtain ⟨f, hf⟩ := (IsIntegralClosure.isIntegral_iff (A := TateIntegralClosure₂ p)).1 int
  exact ⟨r, f, ne, by rw [hf, Algebra.smul_def]⟩

end TateIntegralClosure₂

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
