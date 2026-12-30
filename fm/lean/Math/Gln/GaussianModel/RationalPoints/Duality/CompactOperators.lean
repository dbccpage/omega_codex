import Gln.GaussianModel.RationalPoints.Duality.IsotypicComponents

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros MeasureTheory Filter Topology ComplexConjugate Set
open Complex (I)
open scoped InnerProductSpace
variable {Z : Flow} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : UnitaryFlowRepresentation Z H) {ψ φ : Z → ℝ}

theorem sqrt_exp (z : Z) : √(Z.exp z) = Real.exp (Z.pos z / 2) := (Real.exp_half _).symm

theorem integrable_op (b : IsBdd ψ) (v) : Integrable fun z => (√(Z.exp z) * ψ z) • R.U z v :=
  (b.continuous_mul (by fun_prop)).integrable_smul (R.continuous v)

theorem norm_op_le (ψ v) : ‖R.op ψ v‖ ≤ halfMass ψ * ‖v‖ :=
  (norm_integral_le_integral_norm _).trans_eq (by simp [halfMass, norm_smul, integral_mul_const, sqrt_exp])

@[simp] theorem op_zero (v) : R.op 0 v = 0 := by simp [op]

theorem op_sub (b : IsBdd ψ) (c : IsBdd φ) (v) : R.op (ψ - φ) v = R.op ψ v - R.op φ v := by
  simp [op, mul_sub, sub_smul, integral_sub (R.integrable_op b v) (R.integrable_op c v)]

def opL (b : IsBdd ψ) : H →L[ℂ] H := LinearMap.mkContinuous
  { toFun := R.op ψ
    map_add' u v := by simp [op, integral_add (R.integrable_op b u) (R.integrable_op b v)]
    map_smul' a v := by simp [op, smul_comm _ a, integral_smul] } _ (R.norm_op_le ψ)

@[simp] theorem opL_apply (b : IsBdd ψ) (v) : R.opL b v = R.op ψ v := rfl

variable [CompleteSpace H]

theorem inner_op (b : IsBdd ψ) (u v) : ⟪u, R.op ψ v⟫_ℂ = ∫ z, (√(Z.exp z) * ψ z) • ⟪u, R.U z v⟫_ℂ := by
  simp only [op, ← integral_inner (R.integrable_op b v), inner_smul_right_eq_smul]

theorem op_inner (b : IsBdd ψ) (u v) : ⟪R.op ψ u, v⟫_ℂ = ∫ z, (√(Z.exp z) * ψ z) • ⟪R.U z u, v⟫_ℂ := by
  rw [← inner_conj_symm, R.inner_op b, ← integral_conj]; simp

theorem re_inner_op (b : IsBdd ψ) (u v) : (⟪u, R.op ψ v⟫_ℂ).re = ∫ z, √(Z.exp z) * ψ z * (⟪u, R.U z v⟫_ℂ).re := by
  rw [R.inner_op b, ← RCLike.re_to_complex,
    ← integral_re ((b.continuous_mul (by fun_prop)).integrable_smul (continuous_const.inner (R.continuous v)))]
  simp

variable {R}

theorem Family.trace_op {σ t k} {ι : Type} [Fintype ι] {u : ι → H} (f : R.Family σ t k u) (b : IsBdd ψ) :
    ∑ j, (⟪R.op ψ (u j), u j⟫_ℂ).re = k * (Zeros.trace σ.char t ψ).re := by
  simp only [← inner_conj_symm (R.op _ _), Complex.conj_re, R.re_inner_op b]
  rw [← integral_finsetSum _ fun j _ => by
    exact (b.continuous_mul (by fun_prop)).integrable_smul (Complex.continuous_re.comp (continuous_const.inner (R.continuous _))),
    Zeros.trace, ← RCLike.re_to_complex, ← integral_re (b.integrable_exp_mul _ σ.continuous_char), ← integral_const_mul]
  congr with z
  rw [← Finset.mul_sum, f.trace, trace_twist, RCLike.re_to_complex, mul_left_comm, ← Complex.re_ofReal_mul (_ * _), sqrt_exp]
  congr 2
  simp [add_mul, Complex.exp_add]; ring_nf

theorem isCompact_of_sum_le {T : H →L[ℂ] H} {c : ℝ} (h : ∀ (n : ℕ) (u : Fin n → H), Orthonormal ℂ u → ∑ j, ‖T (u j)‖ ^ 2 ≤ c) :
    IsCompactOperator T := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  let s := {x | ∃ (n : ℕ) (u : Fin n → H), Orthonormal ℂ u ∧ ∑ j, ‖T (u j)‖ ^ 2 = x}
  obtain ⟨_, ⟨n, u, o, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (s := s) ⟨_, 0, ![], by simp, rfl⟩ (sub_lt_self _ (by positivity : 0 < (ε / 2) ^ 2))
  let W := Submodule.span ℂ (range u)
  have : FiniteDimensional ℂ W := .span_of_finite ℂ (finite_range u)
  have unit (v) (m : v ∈ Wᗮ) (one : ‖v‖ = 1) : ‖T v‖ ≤ ε / 2 := by
    have := le_csSup (s := s) ⟨c, by rintro _ ⟨n, u, o, rfl⟩; exact h n u o⟩ ⟨_, Matrix.vecCons v u,
      orthonormal_vecCons_iff.2 ⟨one, fun j => W.inner_left_of_mem_orthogonal (Submodule.subset_span ⟨j, rfl⟩) m, o⟩, rfl⟩
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at this
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have small (v) (m : v ∈ Wᗮ) : ‖T v‖ ≤ ε / 2 * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | ne
    · simp
    have := unit _ (Wᗮ.smul_mem _ m) (norm_smul_inv_norm (𝕜 := ℂ) ne)
    rwa [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_le_iff₀' (norm_pos_iff.2 ne)] at this
  refine ⟨T ∘L W.starProjection, (isCompactOperator_of_locallyCompactSpace_dom W.orthogonalProjectionOnto).clm_comp (T ∘L W.subtypeL), ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans_lt (half_lt_self pos)
  simpa using (small _ (Wᗮ.starProjection_apply_mem v)).trans (mul_le_mul_of_nonneg_left (Wᗮ.norm_starProjection_apply_le v) (by positivity))

theorem Bessel.isCompact {S} (B : R.Bessel S) (c : Continuous ψ) (b : IsBdd ψ) (p : 0 ≤ ψ) : IsCompactOperator (R.opL b) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨r, sub⟩ := (b.compact.image Z.continuous_pos).isBounded.subset_ball 0
  have k := Z.isCompact_preimage_pos (isCompact_closedBall 0 r)
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt pos (∫ z in Z.pos ⁻¹' Metric.closedBall 0 r, Real.exp (Z.pos z / 2))
  obtain ⟨φ, m, s, le⟩ := flowTestFunctions.dense c b.compact Metric.isOpen_ball (image_subset_iff.1 sub) d
  refine ⟨R.opL (flowTestFunctions.isBdd m), isCompact_of_sum_le fun n u o => B m (fun z => (p z).trans (le z).1) o, ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (halfMass_nonneg (ψ - φ)) fun v => ?_).trans_lt (lt.trans_le' ?_)
  · simpa [R.op_sub b (flowTestFunctions.isBdd m)] using R.norm_op_le (ψ - φ) v
  rw [← integral_mul_const, halfMass, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Z.pos ⁻¹' Metric.closedBall 0 r) fun z n => by
    have n : z ∉ Z.pos ⁻¹' Metric.ball 0 r := fun m => n (Metric.ball_subset_closedBall m)
    simp [image_eq_zero_of_notMem_tsupport fun m => n (s m), image_eq_zero_of_notMem_tsupport fun m => n (image_subset_iff.1 sub m)]]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (ContinuousOn.integrableOn_compact k (by fun_prop)) (.of_forall fun z => ?_)
  exact mul_le_mul_of_nonneg_left (abs_le.2 (by constructor <;> dsimp <;> linarith [le z])) (Real.exp_nonneg _)

end GaussianFoundations.Points.UnitaryFlowRepresentation
