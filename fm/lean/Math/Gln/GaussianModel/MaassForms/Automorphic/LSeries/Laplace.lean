import Gln.GaussianModel.MaassForms.Statement

noncomputable section
namespace Maass.Automorphic.Series
open InnerProductSpace Filter Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped Laplacian ContDiff MatrixGroups

section plane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E} {φ : ℂ → ℂ} {z : ℂ}

theorem laplacian_eq (F : ℂ → E) (z : ℂ) : Δ F z = fderiv ℝ (fderiv ℝ F) z 1 1 + fderiv ℝ (fderiv ℝ F) z I I := by
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

theorem hasFDerivAt_fderiv (h : ContDiffAt ℝ 2 F z) : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
  ((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

theorem laplacian_comp (h : ContDiffAt ℝ 2 F (φ z)) (a : AnalyticAt ℂ φ z) : Δ (F ∘ φ) z = Complex.normSq (deriv φ z) • Δ F (φ z) := by
  have c : ContDiffAt ℝ 2 (F ∘ φ) z := h.comp z (a.contDiffAt.restrict_scalars ℝ)
  have k (v : ℂ) : fderiv ℝ (fderiv ℝ (F ∘ φ)) z v v =
      fderiv ℝ F (φ z) (v * (deriv (deriv φ) z * v)) + fderiv ℝ (fderiv ℝ F) (φ z) (deriv φ z * v) (deriv φ z * v) := by
    have e : (fun w => fderiv ℝ (F ∘ φ) w v) =ᶠ[𝓝 z] fun w => fderiv ℝ F (φ w) (deriv φ w * v) := by
      filter_upwards [a.eventually_analyticAt, a.continuousAt.eventually (h.eventually (by simp))] with w p q
      rw [((q.differentiableAt two_ne_zero).hasFDerivAt.comp w p.differentiableAt.hasDerivAt.complexToReal_fderiv).fderiv]; simp
    have p := (((hasFDerivAt_fderiv h).comp z a.differentiableAt.hasDerivAt.complexToReal_fderiv).clm_apply
      (a.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv.mul_const v)).congr_of_eventuallyEq e
    simpa using congr($(((hasFDerivAt_fderiv c).clm_apply (hasFDerivAt_const v z)).unique p) v)
  rw [laplacian_eq, laplacian_eq, k, k]
  generalize deriv φ z = u
  rw [show u * 1 = u.re • (1 : ℂ) + u.im • I by simp, show u * I = (-u.im) • (1 : ℂ) + u.re • I by simp [Complex.ext_iff],
    mul_left_comm I, Complex.I_mul_I]
  simp only [map_add, map_smul, add_apply, smul_apply, one_mul, mul_one, mul_neg, map_neg, Complex.normSq_apply]
  module

end plane

structure HasEigenvalue (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -z.im ^ 2 * Δ (f ∘ ofComplex) z = μ * f z

namespace HasEigenvalue
variable {μ : ℂ} {f g : ℍ → ℂ}

theorem contDiffAt (h : HasEigenvalue μ f) {z : ℂ} (p : 0 < z.im) : ContDiffAt ℝ ∞ (f ∘ ofComplex) z :=
  h.smooth.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds p)

theorem twice (h : HasEigenvalue μ f) {z : ℂ} (p : 0 < z.im) : ContDiffAt ℝ 2 (f ∘ ofComplex) z := (h.contDiffAt p).of_le ENat.LEInfty.out

theorem continuous (h : HasEigenvalue μ f) : Continuous f :=
  (h.smooth.continuousOn.comp_continuous continuous_coe fun z => z.im_pos).congr (by simp)

theorem laplacian (h : HasEigenvalue μ f) {z : ℂ} (p : 0 < z.im) : Δ (f ∘ ofComplex) z = -μ / z.im ^ 2 * f (ofComplex z) := by
  have e : -z.im ^ 2 * Δ (f ∘ ofComplex) z = _ := h.laplace ⟨z, p⟩
  have : (z.im : ℂ) ≠ 0 := by simpa using p.ne'
  rw [ofComplex_apply_of_im_pos p]; field_simp; linear_combination -e

theorem zero : HasEigenvalue μ 0 := ⟨contDiffOn_const, fun z => by simp [laplacian_eq]⟩

theorem add (h : HasEigenvalue μ f) (k : HasEigenvalue μ g) : HasEigenvalue μ (f + g) := ⟨h.smooth.add k.smooth, fun z => by
  rw [Pi.add_comp, (h.twice z.im_pos).laplacian_add (k.twice z.im_pos), mul_add, h.laplace, k.laplace, ← mul_add]; rfl⟩

theorem smul (h : HasEigenvalue μ f) (c : ℂ) : HasEigenvalue μ (c • f) := ⟨h.smooth.const_smul c, fun z => by
  rw [Pi.smul_comp, laplacian_smul c (h.twice z.im_pos), mul_smul_comm, h.laplace, ← mul_smul_comm]; rfl⟩

theorem sub (h : HasEigenvalue μ f) (k : HasEigenvalue μ g) : HasEigenvalue μ (f - g) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, HasEigenvalue μ (f i)) : HasEigenvalue μ (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

theorem comp_gl (h : HasEigenvalue μ f) {γ : GL (Fin 2) ℝ} (d : 0 < γ.val.det) : HasEigenvalue μ fun z => f (γ • z) := by
  have e : (fun z => f (γ • z)) ∘ ofComplex = (f ∘ ofComplex) ∘ fun z => ((γ • ofComplex z : ℍ) : ℂ) := by ext z; simp
  refine ⟨fun z p => ?_, fun z => ?_⟩ <;> rw [e]
  · exact ((h.contDiffAt (γ • ofComplex z).im_pos).comp z ((analyticAt_smul d ⟨z, p⟩).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  · rw [laplacian_comp (φ := fun z => (γ • ofComplex z : ℍ)) (h.twice (γ • ofComplex z).im_pos) (analyticAt_smul d z), deriv_smul d,
      ← h.laplace, ofComplex_apply, im_smul_eq_div_normSq, Matrix.GeneralLinearGroup.val_det_apply, abs_of_pos d]
    simp; ring

theorem comp (h : HasEigenvalue μ f) (γ : SL(2, ℝ)) : HasEigenvalue μ fun z => f (γ • z) :=
  h.comp_gl (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp)

theorem comp_int (h : HasEigenvalue μ f) (γ : SL(2, ℤ)) : HasEigenvalue μ fun z => f (γ • z) := h.comp γ

end HasEigenvalue
end Maass.Automorphic.Series
