import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.TotalDerivative

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace Calculus

open Classical in
def near (φ : G k n → ℂ) (g : G k n) (a : Lie n) : ℂ := if h : IsUnit a then φ (g * atInfinity h.unit) else 0

@[simp] theorem near_val (g : G k n) (a : GL (Fin n) ℂ) : near φ g a.1 = φ (g * atInfinity a) := by simp [near]

theorem near_mul (g : G k n) (a : GL (Fin n) ℂ) (x : Lie n) : near φ g (a.1 * x) = near φ (g * atInfinity a) x := by
  by_cases h : IsUnit x
  · obtain ⟨b, rfl⟩ := h
    rw [← Units.val_mul, near_val, near_val, map_mul, mul_assoc]
  · simp [near, h]

theorem near_exp (g : G k n) (a : GL (Fin n) ℂ) (X : Lie n) (t : ℝ) :
    near φ g (a.1 * NormedSpace.exp (t • X)) = φ (g * atInfinity a * flow X t) := by
  rw [near_mul]; exact near_val _ (Matrix.isUnit_exp _).unit

theorem differentiableAt_near (h : IsSmooth φ) (g : G k n) (a : GL (Fin n) ℂ) : DifferentiableAt ℝ (near φ g) a.1 := by
  have one (g) : DifferentiableAt ℝ (near φ g) 1 := by
    refine differentiableAt_one (fun X => near (derivs [X] φ) g) (fun X => ?_) ?_
    · refine ((Units.isOpenEmbedding_val (R := Lie n)).continuousAt_iff (x := 1)).1 ?_
      simp only [Function.comp_def, near_val]
      exact ((h.continuous _).comp (continuous_atInfinity.const_mul g)).continuousAt
    · rintro X _ ⟨a, rfl⟩ t
      have := h.hasDerivAt X (g * atInfinity a) t
      rw [← near_exp (φ := derivs [X] φ)] at this
      exact this.congr_of_eventuallyEq (.of_forall fun t => near_exp g a X t)
  have := one (g * atInfinity a)
  rw [← a.inv_mul] at this
  refine (this.comp a.1 (differentiableAt_id.const_mul a⁻¹.1)).congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp only [Function.comp_apply, near_mul, map_inv, mul_inv_cancel_right]

theorem fderiv_near (h : IsSmooth φ) (g : G k n) (a : GL (Fin n) ℂ) (X : Lie n) :
    fderiv ℝ (near φ g) a.1 (a.1 * X) = derivs [X] φ (g * atInfinity a) := by
  have := (differentiableAt_near h g a).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_exp X 0).const_mul a.1) (by simp)
  simp only [Function.comp_def, near_exp, zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this.deriv.symm

def gradient (φ : G k n → ℂ) (g : G k n) : Lie n →ₗ[ℝ] ℂ := (fderiv ℝ (near φ g) 1).toLinearMap

theorem derivs_eq_gradient (h : IsSmooth φ) (X L g) : derivs (X :: L) φ g = gradient (derivs L φ) g X := by
  have := fderiv_near (h.derivs L) g 1 X
  rw [map_one, mul_one, Units.val_one, one_mul] at this
  exact this.symm

theorem contDiffOn_near (h : IsSmooth φ) (g : G k n) : ContDiffOn ℝ ∞ (near φ g) {a | IsUnit a} := by
  have diff {φ : G k n → ℂ} (h : IsSmooth φ) : DifferentiableOn ℝ (near φ g) {a | IsUnit a} :=
    fun a ha => (differentiableAt_near h g ha.unit).differentiableWithinAt
  refine contDiffOn_infty.2 fun m => ?_
  induction m generalizing φ with
  | zero => exact contDiffOn_zero.2 (diff h).continuousOn
  | succ m ih =>
    refine contDiffOn_succ_of_fderiv_apply (n := m) (diff h) (by simp) fun Y => ?_
    let b := Module.finBasis ℝ (Lie n)
    have inv : ContDiffOn ℝ m (fun a : Lie n => Ring.inverse a * Y) {a | IsUnit a} :=
      fun a ha => ((contDiffAt_ringInverse ℝ ha.unit).mul contDiffAt_const).contDiffWithinAt
    refine (ContDiffOn.sum (s := .univ) fun i _ =>
      ((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn inv).smul (ih (h.derivs [b i]))).congr ?_
    rintro _ ⟨a, rfl⟩
    rw [fderivWithin_of_isOpen Units.isOpen a.isUnit]
    conv_lhs => rw [← a.mul_inv_cancel_left Y, fderiv_near h, derivs_eq_gradient h, ← b.sum_repr (a⁻¹.1 * Y), map_sum]
    simp [derivs_eq_gradient h]

def ofPi : (Fin n → Fin n → ℂ) ≃L[ℝ] Lie n := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv

theorem isUnit_iff {a : Lie n} : IsUnit a ↔ a.det ≠ 0 := by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end Calculus
open Calculus

theorem isSmooth_of_contDiffOn {Φ : (Fin n → Fin n → ℂ) → ℂ} (h : ContDiffOn ℝ ∞ Φ {a | (Matrix.of a).det ≠ 0}) :
    IsSmooth fun g : G k n => Φ (infPart g).1 := by
  refine isSmooth_of_class (fun φ => ∃ Ψ : Lie n → ℂ, ContDiffOn ℝ ∞ Ψ {a | IsUnit a} ∧ φ = fun g => Ψ (infPart g).1) ?_
    ⟨Φ ∘ ofPi.symm, h.comp ofPi.symm.contDiff.contDiffOn fun a ha => Calculus.isUnit_iff.1 ha, rfl⟩
    ⟨0, fun a ha g => by simp only [map_mul, infPart_of_mem_Cong ha, mul_one]⟩
  rintro _ ⟨Ψ, h, rfl⟩
  refine ⟨h.continuousOn.comp_continuous (Units.continuous_val.comp continuous_infPart) fun g => Units.isUnit _, fun X =>
    ⟨_, ⟨fun a => fderiv ℝ Ψ a (a * X), (h.fderiv_of_isOpen Units.isOpen le_rfl).clm_apply
      (contDiffOn_id.mul contDiffOn_const), rfl⟩, fun g => ?_⟩⟩
  have := ((h.contDiffAt (Units.nhds (infPart g))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((Calculus.hasDerivAt_exp X 0).const_mul (infPart g).1) (by simp)
  simpa [Function.comp_def, infPart_flow] using this

theorem derivs_add_cons (h : IsSmooth φ) (X Y L) : derivs ((X + Y) :: L) φ = derivs (X :: L) φ + derivs (Y :: L) φ := by
  ext g; simp [derivs_eq_gradient h]

theorem derivs_sum_cons (h : IsSmooth φ) (s : Finset ι) (X : ι → Lie n) (L) :
    derivs ((∑ i ∈ s, X i) :: L) φ = ∑ i ∈ s, derivs (X i :: L) φ := by
  ext g; simp [derivs_eq_gradient h]

theorem derivs_comm (h : IsSmooth φ) (X Y : Lie n) : derivs [X, Y] φ - derivs [Y, X] φ = derivs [X * Y - Y * X] φ := by
  ext g
  have sm : ContDiffAt ℝ ∞ (near φ g) 1 := (contDiffOn_near h g).contDiffAt (Units.nhds 1)
  have two (X Y) : derivs [X, Y] φ g = derivs [X * Y] φ g + fderiv ℝ (fderiv ℝ (near φ g)) 1 X Y := by
    have der := ((sm.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt.clm_apply
      ((hasFDerivAt_id (𝕜 := ℝ) (1 : Lie n)).mul_const' Y)
    have := (der.congr_of_eventuallyEq (f₁ := near (derivs [Y] φ) g) (by
      filter_upwards [Units.nhds (1 : GL (Fin n) ℂ)]
      rintro _ ⟨a, rfl⟩
      simp [fderiv_near h])).fderiv
    rw [derivs_eq_gradient h, derivs_eq_gradient h]
    rw [id, one_mul] at this
    exact congr($this X)
  rw [Pi.sub_apply, two, two, sm.isSymmSndFDerivAt (by simp) X Y]
  simp [derivs_eq_gradient h]

end AutomorphicGLn.Family
