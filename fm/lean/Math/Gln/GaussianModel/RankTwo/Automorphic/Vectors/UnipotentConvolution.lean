import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.DifferentiationUnderIntegral

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Tate FourierTransform
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {S : Finset (Place F)} {φ : Fn F}

theorem Space.Has.convolve (m : R.Has S φ) {k : mixedSpace F → ℂ} (c : AEStronglyMeasurable k) (i : ∀ n : ℕ, Integrable fun x => ‖x‖ ^ n * ‖k x‖) :
    ∃ φ', R.Has S φ' ∧ (∀ g, φ' g = ∫ x, k x * φ (g * archGL (upperRightHom x))) ∧ (∀ g, W φ' g = ∫ x, k x * W φ (g * archGL (upperRightHom x))) ∧
      ∀ y, W φ' (diagonalGL y 1) = (∫ x, k x * 𝐞 (tr (arch y.1 * x))) * W φ (diagonalGL y 1) := by
  have d : Continuous fun x : mixedSpace F => upperRightHom x := by fun_prop
  have t := m.smooth.tame d c fun n => by
    have l (x : mixedSpace F) : ‖(upperRightHom x).1‖ ≤ 2 + ‖x‖ := (norm_mat_le _).trans_eq (by simp; ring)
    refine ((((i 0).const_mul (2 ^ (2 * n))).add (i (2 * n))).const_mul (2 ^ (2 * n - 1))).mono'
      (((continuous_stretch.comp (continuous_archGL.comp d)).pow n).aestronglyMeasurable.mul c.norm) (.of_forall fun x => ?_)
    rw [stretch, map_inv, arch_archGL, ← AddChar.map_neg_eq_inv, Real.norm_of_nonneg (by positivity)]
    grw [l, l, norm_neg, ← sq, ← pow_mul, add_pow_le zero_le_two (norm_nonneg x)]
    apply le_of_eq; simp only [Pi.add_apply]; ring
  have h (x) := (m.right_arch (upperRightHom x)).smul (k x)
  have e (T : Fn F →L[ℂ] Fn F) (g) := ((BoundedContinuousFunction.evalCLM ℂ g ∘L T).integral_comp_comm (t.2 [])).symm
  have w (g) : W (∫ x, k x • rightBy (archGL (upperRightHom x)) φ) g = ∫ x, k x * W φ (g * archGL (upperRightHom x)) := (e W g).trans (by simp [W_rightBy])
  refine ⟨_, m.of_span t.smooth_integral (fun σ => t.eigen (casimir_mem_operators σ) fun x => (h x).casimir σ)
    (fun σ => t.eigen (lie_mem_operators σ 1) fun x => (h x).centre σ) fun M c p => ?_, e 1, w, fun y => ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero M).1 ((M.mkQL.integral_comp_comm (t.2 [])).symm.trans ?_)
    exact integral_eq_zero_of_ae (.of_forall fun x => (Submodule.Quotient.mk_eq_zero M).2 (M.smul_mem _ (p _)))
  · have a (x) : y.1 * withArch x 0 = withArch (arch y.1 * x) 0 := by apply Adele.ext <;> simp
    rw [w, ← integral_mul_const]
    simp only [archGL_upper, diagonalGL_mul_upper, inv_one, mul_one, m.W_upper, a, psi_withArch, mul_assoc]

end Automorphic.Vectors
