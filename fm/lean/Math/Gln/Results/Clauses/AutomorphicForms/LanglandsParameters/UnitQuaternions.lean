import Mathlib

set_option autoImplicit false

open Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param

theorem mem_sphere_quat (y : Quaternion ℝ) : y ∈ Metric.sphere (0 : Quaternion ℝ) 1 ↔ y.re ^ 2 + y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self]
  exact ⟨fun h => by simp [h], fun h => by nlinarith [norm_nonneg y]⟩

def unitQuaternionToSU2 (y : Metric.sphere (0 : Quaternion ℝ) 1) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![y.val.re + y.val.imI * I, y.val.imJ + y.val.imK * I; -y.val.imJ + y.val.imK * I, y.val.re - y.val.imI * I], by
    have h := (mem_sphere_quat y).1 y.2
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply] <;> nlinarith
    · apply Complex.ext <;> simp [det_fin_two] <;> nlinarith⟩

theorem unitQuaternionToSU2_mul (x y) : unitQuaternionToSU2 (x * y) = unitQuaternionToSU2 x * unitQuaternionToSU2 y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [unitQuaternionToSU2] <;> ring

theorem continuous_unitQuaternionToSU2 : Continuous unitQuaternionToSU2 := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h1 := Quaternion.continuous_re
  have h2 := Quaternion.continuous_imI
  have h3 := Quaternion.continuous_imJ
  have h4 := Quaternion.continuous_imK
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem unitQuaternionToSU2_injective : Function.Injective unitQuaternionToSU2 := fun x y h => by
  have h0 := congrArg (fun s => s.val 0 0) h
  have h1 := congrArg (fun s => s.val 0 1) h
  simp [unitQuaternionToSU2, Complex.ext_iff] at h0 h1
  exact Subtype.ext (Quaternion.ext _ _ h0.1 h0.2 h1.1 h1.2)

theorem unitQuaternionToSU2_surjective : Function.Surjective unitQuaternionToSU2 := fun s => by
  obtain ⟨u, d⟩ := mem_specialUnitaryGroup_iff.1 s.2
  have u := mem_unitaryGroup_iff.1 u
  have k : star s.val = s.val.adjugate := by
    calc star s.val = (s.val.adjugate * s.val) * star s.val := by rw [adjugate_mul, d, one_smul, one_mul]
      _ = _ := by rw [mul_assoc, u, mul_one]
  have k0 := congrFun (congrFun k 0) 0
  have k1 := congrFun (congrFun k 1) 0
  have u0 := congrFun (congrFun u 0) 0
  simp [adjugate_fin_two, star_apply, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two] at k0 k1 u0
  refine ⟨⟨⟨(s.val 0 0).re, (s.val 0 0).im, (s.val 0 1).re, (s.val 0 1).im⟩, (mem_sphere_quat _).2 (by simp only; nlinarith [u0.1])⟩, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [unitQuaternionToSU2] <;> linarith [k0.1, k0.2, k1.1, k1.2]

theorem exists_unit : ∃ e : Metric.sphere (0 : Quaternion ℝ) 1 ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ y, e y = unitQuaternionToSU2 y := by
  have : ProperSpace (Quaternion ℝ) := FiniteDimensional.proper_real _
  let E := Equiv.ofBijective unitQuaternionToSU2 ⟨unitQuaternionToSU2_injective, unitQuaternionToSU2_surjective⟩
  exact ⟨⟨⟨E, unitQuaternionToSU2_mul⟩, continuous_unitQuaternionToSU2, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E) continuous_unitQuaternionToSU2⟩, fun _ => rfl⟩

end MainClauses.ArithmeticGeometry.Param
