import Gln.GaussianModel.Foundations.Laurent.Clifford.TowerDistribution
import Gln.GaussianModel.Foundations.Laurent.Clifford.IrreducibleRepresentations
import Gln.GaussianModel.Foundations.CompactLieGroups.LieAlgebra

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

theorem bound_of_local {X V W : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V] [NormedAddCommGroup W] {f : X → V} {g : X → W}
    (a : Continuous f) (b : Continuous g) (h : ∀ x, g x = 0 → f =O[𝓝 x] g) : ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C * ‖g x‖ := by
  have h (x : X) : f =O[𝓝 x] g := (em _).elim (h x) fun n => ((a.tendsto x).isBigO_one ℝ).trans
    ((isBigO_const_left_iff_pos_le_norm one_ne_zero).2 ⟨‖g x‖ / 2, by positivity, (b.norm.tendsto x).eventually_const_le (half_lt_self (by positivity))⟩)
  have : f =O[𝓟 .univ] g := isCompact_univ.induction_on (p := fun s => f =O[𝓟 s] g) (by simp) (fun _ _ l k => k.mono (principal_mono.2 l))
    (fun _ _ a b => by simpa using a.sup b) fun x _ =>
      have ⟨C, k⟩ := (h x).bound
      ⟨_, nhdsWithin_le_nhds k, isBigO_principal.2 ⟨C, fun _ => id⟩⟩
  obtain ⟨C, c, k⟩ := this.exists_nonneg
  exact ⟨C, c, by simpa using k⟩

variable {G : Type} [Group G] [TopologicalSpace G]

instance (ρ : Irrep G) : NeZero ρ.dim := .of_pos ρ.dim_pos

noncomputable def trace (ρ : Irrep G) : Trace (Mat ρ) where
  map := (ρ.dim : ℝ)⁻¹ • Matrix.traceLinearMap _ ℂ ℂ
  one := by simp
  map_star := by simp [Matrix.star_eq_conjTranspose]
  large := by
    let f : EuclideanSpace ℂ (Fin ρ.dim × Fin ρ.dim) →ₗ[ℂ] Mat ρ := ⟨⟨fun v => .of fun p q => v (q, p), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine ⟨‖f.toContinuousLinearMap‖ ^ 2 * ρ.dim, by positivity, fun A =>
      (pow_le_pow_left₀ (norm_nonneg _) (f.toContinuousLinearMap.le_opNorm (.toLp 2 fun p => A p.2 p.1)) 2).trans_eq ?_⟩
    rw [mul_pow, mul_assoc, EuclideanSpace.norm_sq_eq, LinearMap.smul_apply, Complex.smul_re, smul_eq_mul, mul_inv_cancel_left₀ (NeZero.ne _)]
    simp [Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]

theorem norm_sub_one_le (ρ : Irrep G) (g) : ‖ρ.hom g - 1‖ ≤ 2 := by
  grw [norm_sub_le, CStarRing.norm_of_mem_unitary (by simp [Unitary.mem_iff, ρ.star_eq, ← map_mul])]; norm_num

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

theorem diff_isBigO {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {σ : G →* A} (c : Continuous σ) :
    (fun g => diff σ (Log g)) =O[𝓝 1] fun g => σ g - 1 := by
  refine (hasStrictFDerivAt_matrixLog.hasFDerivAt.isBigO_sub.comp_tendsto (c.tendsto' 1 1 (map_one _))).congr' ?_ .rfl
  filter_upwards [Exp_Log, (((diff σ).continuous.tendsto' 0 0 (map_zero _)).comp tendsto_Log).eventually eventually_matrixLog_exp] with g e h
  simpa [← map_Exp c, e] using h

theorem remainder_isBigO {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {σ : G →* A} (c : Continuous σ) :
    (fun g => σ g - 1 - diff σ (Log g)) =O[𝓝 1] fun g => ‖σ g - 1‖ ^ 2 := by
  refine ((((NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2).comp_tendsto
    (((diff σ).continuous.tendsto' 0 0 (map_zero _)).comp tendsto_Log)).trans ((diff_isBigO c).norm_norm.pow 2)).congr' ?_ .rfl
  filter_upwards [Exp_Log] with g e
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, NormedSpace.expSeries_apply_eq, ← map_Exp c, sub_sub, e]

theorem eq_zero_of_fixed (z : Subgroup.center G = ⊥) {X : Alg G} (h : ∀ g, Ad g X = X) : X = 0 := eq_of_Exp_eq fun t => by
  simpa [z] using Subgroup.mem_center_iff.2 fun g => (Ad_eq_iff.1 (h g) t).eq

theorem trace_diff (z : Subgroup.center G = ⊥) (ρ : Irrep G) (X : Alg G) : (trace ρ).map (diff ρ.hom X) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l => ?_
  obtain ⟨Y, h⟩ : ∃ Y, ∀ X, ⟪Y, X⟫ = l ((trace ρ).map (diff ρ.hom X)) :=
    ⟨(InnerProductSpace.toDual ℝ _).symm (l ∘ₗ (trace ρ).map.restrictScalars ℝ ∘ₗ (diff ρ.hom).toLinearMap).toContinuousLinearMap, by simp⟩
  rw [← h, eq_zero_of_fixed z (X := Y) fun g => ext_inner_right ℝ fun Z => ?_, inner_zero_left]
  rw [← inner_Ad g⁻¹, Ad_inv_Ad, h, h, diff_Ad ρ.continuous]
  simp [trace, Matrix.trace_mul_cycle (ρ.hom g⁻¹), ← map_mul]

theorem traceless (z : Subgroup.center G = ⊥) (ρ : Irrep G) : ∃ C ≥ 0, ∀ g, ‖(trace ρ).map (ρ.hom g - 1)‖ ≤ C * ‖ρ.hom g - 1‖ ^ 2 := by
  have c : Continuous fun g => ρ.hom g - 1 := ρ.continuous.sub continuous_const
  simpa only [norm_pow, norm_norm] using bound_of_local ((trace ρ).map.continuous_of_finiteDimensional.comp' c) (c.norm.fun_pow 2) fun g e => by
    have e : ρ.hom g⁻¹ = 1 := by simp [sub_eq_zero] at e; simp [← ρ.star_eq, e]
    simpa [Function.comp_def, trace_diff z, e] using (((trace ρ).map.toContinuousLinearMap.isBigO_comp _ _).trans
      (remainder_isBigO ρ.continuous)).comp_tendsto ((continuous_const_mul g⁻¹).tendsto' g 1 (by simp))

theorem exists_remainder (ρ : Irrep G) : ∃ (s : Finset (Irrep G)) (C : ℝ), ∀ g, ‖ρ.hom g - 1 - diff ρ.hom (Log g)‖ ≤ C * ‖∑ σ ∈ s, ‖σ.hom g - 1‖ ^ 2‖ := by
  classical
  obtain ⟨s, h⟩ := Irrep.exists_faithful (G := G)
  have c (σ : Irrep G) : Continuous fun g => σ.hom g - 1 := σ.continuous.sub continuous_const
  refine ⟨insert ρ s, (bound_of_local ((c ρ).fun_sub ((diff ρ.hom).continuous.comp' continuous_Log))
    (continuous_finsetSum _ fun σ _ => (c σ).norm.fun_pow 2) fun g e => ?_).imp fun _ => And.right⟩
  obtain rfl := h g fun σ m => by
    simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 e σ (Finset.mem_insert_of_mem m)
  exact (remainder_isBigO ρ.continuous).trans (.of_norm_le fun g => by
    simpa using Finset.single_le_sum (f := fun σ : Irrep G => ‖σ.hom g - 1‖ ^ 2) (fun _ _ => sq_nonneg _) (s.mem_insert_self ρ))

theorem eq_zero_of_diff {X : Alg G} (h : ∀ ρ : Irrep G, diff ρ.hom X = 0) : X = 0 :=
  eq_of_Exp_eq fun t => by simpa using Irrep.eq_one fun ρ => (diff_eq_zero ρ.continuous).1 (h ρ) t

@[simp] theorem star_diff_hom (ρ : Irrep G) (X : Alg G) : star (diff ρ.hom X) = -diff ρ.hom X := star_diff ρ.continuous ρ.star_eq X

end GaussianFoundations.Laurent.Clifford
