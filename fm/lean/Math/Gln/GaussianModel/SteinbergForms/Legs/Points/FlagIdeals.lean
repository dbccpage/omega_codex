import Gln.GaussianModel.SteinbergForms.Theta.Torus.Defs
import Gln.GaussianModel.SteinbergForms.Theta.Adic.DifferentialOperators
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.CM
open Abelian Theta Matrix

variable {V V' ι : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V'] [Fintype ι] {A : Torus V ι} {A' : Torus V' ι}
  {ω : ι → ℝ} {ν : ℝ} {T : Matrix ι ι Qbar} {f : MvPowerSeries ι Qbar}

theorem pull_above_of_triangular (p : ∀ i, 0 < ω i) (b : T.BlockTriangular ω) (a : f ∈ Theta.above ω ν) : (Germ.ofMatrix T).pull f ∈ Theta.above ω ν := by
  refine pull_above p (fun i => ?_) a
  rw [Germ.ofMatrix_apply]
  refine sum_mem fun k _ => ?_
  obtain l | l := lt_or_ge (ω k) (ω i)
  · rw [b l, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (above_anti l (X_above k))

theorem pull_above_iff [DecidableEq ι] (p : ∀ i, 0 < ω i) (u : IsUnit T) (b : T.BlockTriangular ω) :
    (Germ.ofMatrix T).pull f ∈ Theta.above ω ν ↔ f ∈ Theta.above ω ν := by
  let := u.invertible
  refine ⟨fun a => ?_, pull_above_of_triangular p b⟩
  simpa [← Germ.comp_pull, Germ.ofMatrix_comp] using pull_above_of_triangular p (blockTriangular_inv_of_blockTriangular b) a

theorem isUnit_frame [DecidableEq ι] (y : Polarised A) : IsUnit y.frame := mulVec_injective_iff_isUnit.1 y.injective

theorem pull_mem_ideal [DecidableEq ι] {y : Polarised A} {z : Polarised A'} {P : Matrix ι ι Qbar} (w : y.weight = z.weight) (u : IsUnit P)
    (e : P * y.frame = z.frame * T) (b : T.BlockTriangular z.weight) : (Germ.ofMatrix P).pull f ∈ y.ideal ν ↔ f ∈ z.ideal ν := by
  rw [y.mem_ideal, z.mem_ideal, ← Germ.comp_pull, Germ.ofMatrix_comp, e, ← Germ.ofMatrix_comp, Germ.comp_pull, w]
  exact pull_above_iff z.weight_pos (isUnit_of_mul_isUnit_right (e ▸ u.mul (isUnit_frame y))) b

theorem ideal_eq_of_long {y : Polarised A} {z : Polarised A'} (w : y.weight = z.weight)
    (h : ∀ l k, z.weight l < z.weight k → ∀ i, y.frame i l = z.frame i l) : y.ideal = z.ideal := by
  classical
  obtain ⟨Q, q⟩ := isUnit_frame z
  ext ν f
  simpa using pull_mem_ideal (f := f) (ν := ν) (T := Q⁻¹.1 * y.frame) w isUnit_one (by rw [← q, Units.mul_inv_cancel_left, one_mul]) fun k l c => by
    simp only [mul_apply, h l k c]
    rw [← mul_apply, ← q, Units.inv_mul, one_apply_ne (by rintro rfl; exact c.false)]

end SteinbergForms.CM
