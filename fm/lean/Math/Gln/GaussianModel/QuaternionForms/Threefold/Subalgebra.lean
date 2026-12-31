import Mathlib

namespace QuaternionForms.Threefold
open Module
open scoped Quaternion

theorem finrank_subalgebra (D : Subalgebra ℝ ℍ) : finrank ℝ D = 1 ∨ finrank ℝ D = 2 ∨ finrank ℝ D = 4 := by
  let _ : DivisionRing D := divisionRingOfFiniteDimensional ℝ D
  have h : finrank ℝ D ∣ 4 := ⟨_, (Quaternion.finrank_eq_four.symm.trans (finrank_mul_finrank ℝ D ℍ).symm)⟩
  have := Nat.le_of_dvd four_pos h
  interval_cases finrank ℝ D <;> omega

theorem exists_imaginary {D : Subalgebra ℝ ℍ} (n : D ≠ ⊥) : ∃ i ∈ D, i * i = -1 := by
  obtain ⟨a, m, k⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 n)
  have e : a.im = a - algebraMap ℝ ℍ a.re := (Quaternion.sub_re_self a).symm
  have z : ‖a.im‖ ≠ 0 := fun z => k (Algebra.mem_bot.2 ⟨a.re, (sub_eq_zero.1 (e ▸ norm_eq_zero.1 z)).symm⟩)
  refine ⟨‖a.im‖⁻¹ • a.im, D.smul_mem (e ▸ sub_mem m (D.algebraMap_mem _)) _, ?_⟩
  rw [← sq, Quaternion.sq_eq_neg_normSq.2 (by simp), Quaternion.normSq_eq_norm_mul_self, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z]
  simp

theorem subalgebra_cases (D : Subalgebra ℝ ℍ) : Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ) := by
  refine (finrank_subalgebra D).imp (fun h => ?_) (.imp (fun h => ?_) fun h => ?_)
  · obtain rfl := Subalgebra.eq_bot_of_finrank_one h
    exact ⟨Algebra.botEquiv ℝ ℍ⟩
  · obtain ⟨i, m, e⟩ := exists_imaginary (D := D) (by rintro rfl; simp at h)
    let f : ℂ →ₐ[ℝ] D := Complex.liftAux ⟨i, m⟩ (Subtype.ext e)
    have k : Function.Injective f.toLinearMap := f.toRingHom.injective
    exact ⟨.symm (.ofBijective f ⟨k, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h])).1 k⟩)⟩
  · obtain rfl : D = ⊤ := Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans Quaternion.finrank_eq_four.symm))
    exact ⟨Subalgebra.topEquiv⟩

end QuaternionForms.Threefold
