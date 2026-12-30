import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Induction
open InnerProductSpace
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (M N : V →L[ℝ] V)

local notation "𝐞" => stdOrthonormalBasis ℝ V

def mat : (V →L[ℝ] V) ≃ₐ[ℝ] Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  (Module.End.toContinuousLinearMap V).symm.trans (LinearMap.toMatrixAlgEquiv (𝐞).toBasis)

theorem mat_apply (i j) : mat M i j = ⟪𝐞 i, M (𝐞 j)⟫ :=
  (LinearMap.toMatrix_apply (𝐞).toBasis (𝐞).toBasis M.toLinearMap i j).trans ((𝐞).repr_apply_apply _ i)

theorem det_mat : M.det = (mat M).det := (LinearMap.det_toMatrix (𝐞).toBasis M.toLinearMap).symm

theorem contDiff_det : ContDiff ℝ 1 fun M : V →L[ℝ] V => M.det := by
  simp only [det_mat, Matrix.det_apply', mat_apply]
  exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => contDiff_const.inner ℝ (by fun_prop))

def detFDeriv : (V →L[ℝ] V) →L[ℝ] ℝ := fderiv ℝ ContinuousLinearMap.det M

@[fun_prop] theorem continuous_detDeriv : Continuous (detFDeriv (V := V)) := contDiff_det.continuous_fderiv one_ne_zero

theorem hasDerivAt_det {f : ℝ → V →L[ℝ] V} {N t} (h : HasDerivAt f N t) : HasDerivAt (fun t => (f t).det) (detFDeriv (f t) N) t :=
  (contDiff_det.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h

open Polynomial in
theorem detDeriv_mul : detFDeriv M (N * M) = M.det * ∑ i, ⟪𝐞 i, N (𝐞 i)⟫ := by
  have a := hasDerivAt_det ((((hasDerivAt_id (0 : ℝ)).smul_const N).const_add 1).mul_const M)
  have b := ((1 + (X : ℝ[X]) • (mat N).map C).det.hasDerivAt 0).const_mul M.det
  rw [Matrix.derivative_det_one_add_X_smul] at b
  simpa [Matrix.trace, mat_apply] using a.unique (b.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [det_mat, map_mul, Matrix.det_mul, ← coe_evalRingHom, RingHom.map_det]
    rw [mul_comm]
    congr 2
    rw [map_add, map_add, map_one, map_one, map_smul]
    ext; simp [-X_mul_C]))

omit [FiniteDimensional ℝ V] in
theorem inner_self_eq_zero_of_skew {N : V →L[ℝ] V} (h : ∀ X Y, ⟪N X, Y⟫ = -⟪X, N Y⟫) (X) : ⟪X, N X⟫ = 0 := by
  linarith [h X X, real_inner_comm X (N X)]

theorem det_ne_zero {M : V →L[ℝ] V} (h : ∀ X, M X = 0 → X = 0) : M.det ≠ 0 :=
  fun e => (LinearMap.bot_lt_ker_of_det_eq_zero e).ne' (LinearMap.ker_eq_bot'.2 h)

theorem det_one_sub_nonneg (h : ∀ X, ‖M X‖ ≤ ‖X‖) : 0 ≤ (1 - M).det := by
  by_contra! n
  obtain ⟨t, ⟨p, l⟩, e⟩ := intermediate_value_Ioo' zero_le_one (f := fun t : ℝ => (1 - t • M).det)
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn (a := 0) ⟨by simpa using n, by simp [det_mat]⟩
  refine det_ne_zero (fun X e => norm_le_zero_iff.1 ?_) e
  have : ‖X‖ = t * ‖M X‖ := by rw [← norm_smul_of_nonneg p.le]; exact congrArg _ (sub_eq_zero.1 e)
  nlinarith [h X]

theorem freudenthal_identity {T : Submodule ℝ V} {ι : Type*} [Fintype ι] (f : OrthonormalBasis ι ℝ T) (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (fix : ∀ X ∈ T, A X = X) (iso : ∀ X Y, ⟪A X, A Y⟫ = ⟪X, Y⟫) (h : ∀ X Y, B X (A Y) - B X Y = ⟪X, N Y⟫) (m : M = 1 - A * (1 - T.starProjection)) :
    M.det * ∑ i, B (𝐞 i) (𝐞 i) = M.det * ∑ j, B (f j) (f j) - detFDeriv M N := by
  obtain ⟨b, k⟩ : ∃ b : V →L[ℝ] V, ∀ X Y, ⟪X, b Y⟫ = B X Y :=
    ⟨continuousLinearMapOfBilin B.flip, fun X Y => by rw [real_inner_comm, continuousLinearMapOfBilin_apply]; rfl⟩
  have p (X) := fix _ (T.starProjection_apply_mem X)
  have q (X) : T.starProjection (A X) = T.starProjection X := by simp [f.starProjection_eq_sum_rankOne, ← iso _ X, fix]
  have : b * M = b * T.starProjection * M - N := ContinuousLinearMap.ext fun Y => ext_inner_left ℝ fun X => by
    simp [m, p, q, inner_sub_right, k, ← h, T.starProjection_eq_self_iff.2 (T.starProjection_apply_mem Y)]; ring
  have := congrArg (detFDeriv M) this
  rw [map_sub, detDeriv_mul, detDeriv_mul] at this
  simp only [← k, this]
  congr 2
  refine (LinearMap.trace_eq_sum_inner (b ∘L T.starProjection).toLinearMap _).symm.trans ?_
  simp only [f.starProjection_eq_sum_rankOne, ContinuousLinearMap.comp_finsetSum, comp_rankOne, ContinuousLinearMap.toLinearMap_sum, map_sum, trace_rankOne]

end GaussianFoundations.Motives.Induction
