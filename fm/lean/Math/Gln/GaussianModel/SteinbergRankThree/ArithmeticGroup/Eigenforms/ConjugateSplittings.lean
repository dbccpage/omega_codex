import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RingTheory.SimpleRing.Matrix

namespace SteinbergRankThree.Forms

open GaussianFoundations.Ideles Matrix

theorem exists_conj {K : Type} [Field K] (σ : M3 K →ₙ+* M3 K) (h : ∀ x, σ (scalar _ x) = scalar _ x) : ∃ c : GL (Fin 3) K, ∀ m, σ m = c.1 * m * c⁻¹.1 := by
  let a : M3 K →ₐ[K] M3 K := { σ with map_one' := by simpa using h 1, commutes' := h }
  have i := a.toRingHom.injective
  let b := AlgEquiv.ofBijective a ⟨i, LinearMap.surjective_of_injective (f := a.toLinearMap) i⟩
  obtain ⟨T, e⟩ := ((toLinAlgEquiv'.symm.trans b).trans toLinAlgEquiv').eq_linearEquivConjAlgEquiv
  refine ⟨Units.map (toLinAlgEquiv' (R := K) (n := Fin 3)).symm.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv T), fun m => toLinAlgEquiv'.injective ?_⟩
  have e := congr($e (toLinAlgEquiv' m))
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at e
  rw [map_mul, map_mul]
  erw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact e

variable {p : ℕ} [Fact p.Prime]

theorem exists_scalar_mul_mem {c : GL (Fin 3) ℚ_[p]} (h : ∀ i j k l, ‖c⁻¹.1 i j‖ * ‖c.1 k l‖ ≤ 1) : ∃ d ∈ maximalAt p, ∀ m, c.1 * m * c⁻¹.1 = d.1 * m * d⁻¹.1 := by
  obtain ⟨⟨k, l⟩, m⟩ := Finite.exists_max fun x : _ × _ => ‖c.1 x.1 x.2‖
  have z : c.1 k l ≠ 0 := fun z => c.ne_zero (Matrix.ext fun i j => by simpa [z] using m (i, j))
  refine ⟨⟨(c.1 k l)⁻¹ • c.1, c.1 k l • c⁻¹.1, by simp [z, -coe_units_inv], by simp [z, -coe_units_inv]⟩,
    mem_maximalAt_iff_inv.2 ⟨fun i j => ?_, fun i j => ?_⟩, by simp [z, -coe_units_inv]⟩
  · simpa [inv_mul_le_one₀ (norm_pos_iff.2 z)] using m (i, j)
  · simpa [mul_comm, -coe_units_inv] using h i j k l

theorem exists_conj_maximal [Datum] {e : Split ℚ_[p]} {v} (a : e.IsAt v) (b : e.Integral) (σ : M3 ℚ_[p] →ₙ+* M3 ℚ_[p]) (h : ∀ x, σ (scalar _ x) = scalar _ x)
    (n : ∀ d, ∃ m : M3 ℚ_[p], (∀ i j, ‖m i j‖ ≤ 1) ∧ σ m = e.mat (addr (basisD d))) : ∃ c ∈ maximalAt p, ∀ m, σ m = c.1 * m * c⁻¹.1 := by
  obtain ⟨c, h⟩ := exists_conj σ h
  choose m n o using n
  simp only [h] at o ⊢
  refine exists_scalar_mul_mem fun i j k l => ?_
  have x := ((b 1 (.single j k 1)).2 fun _ _ => by rw [single_apply]; split <;> simp).2
  have := congrArg (fun x => c⁻¹.1 * e.mat x * c.1) (Alg.sum_coord (e.single (.single j k 1)))
  simp only [map_sum, e.mat_smul, ← o, e.mat_single, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul,
    mul_one, Units.inv_mul_cancel_left] at this
  rw [← norm_mul, show c⁻¹.1 i j * c.1 k l = (c⁻¹.1 * (Matrix.single j k 1 * c.1) : M3 ℚ_[p]) i l by simp [Matrix.mul_apply, single_apply, ite_and],
    ← this, Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [Matrix.smul_apply, norm_smul, a]
  exact (mul_le_of_le_one_right (norm_nonneg _) (n ..)).trans (by simpa using x d v)

end SteinbergRankThree.Forms
