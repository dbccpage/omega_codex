import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.Determinant
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace FormsAsCovers.Summit.Tempered.Mean

open Polynomial Infinity.Capelli

section

variable {A M : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M] {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) A}

theorem exists_row (h : HasGLCommutators L) (S : Subalgebra ℂ A) (mem : ∀ a b, L a b ∈ S) (μ : Fin (n + 1) → ℂ) :
    ∃ D : Fin n → A, (∀ i, D i ∈ S) ∧ ∀ f : M, HasParameters L μ f → aeval (L 0 0) (rooted μ) • f = ∑ i, L 0 i.succ • D i • f := by
  suffices ∀ p : ℂ[X], (∀ a b, aeval L p a b ∈ S) ∧ ∃ D : Fin n → A, (∀ i, D i ∈ S) ∧ aeval (L 0 0) p = aeval L p 0 0 + ∑ i, L 0 i.succ * D i from
    (this (rooted μ)).2.imp fun D k => ⟨k.1, fun f e => by simp [k.2, add_smul, e.aeval h, Finset.sum_smul, mul_smul]⟩
  intro p
  induction p using Polynomial.induction_on with
  | C c => exact ⟨fun a b => by rw [aeval_C, Matrix.algebraMap_matrix_apply]; split_ifs <;> simp, 0, by simp, by simp [Matrix.algebraMap_matrix_apply]⟩
  | add p q x y =>
    obtain ⟨⟨x, D, d, e⟩, y, E, d', e'⟩ := And.intro x y
    exact ⟨fun a b => by rw [map_add]; exact add_mem (x a b) (y a b), D + E, fun i => add_mem (d i) (d' i), by simp [e, e', mul_add, Finset.sum_add_distrib]; abel⟩
  | monomial j c x =>
    rw [pow_succ', mul_left_comm]
    generalize C c * X ^ j = p at x
    obtain ⟨x, D, d, e⟩ := x
    have swap (i : Fin n) : L 0 0 * L 0 i.succ = L 0 i.succ * L 0 0 - L 0 i.succ := by
      rw [eq_add_of_sub_eq' (h 0 0 0 i.succ)]; simp [(Fin.succ_ne_zero i).symm, sub_eq_add_neg]
    simp only [map_mul, aeval_X, Matrix.mul_apply]
    refine ⟨fun a b => sum_mem fun i _ => mul_mem (mem ..) (x ..), fun i => (L 0 0 - 1) * D i - aeval L p i.succ 0,
      fun i => sub_mem (mul_mem (sub_mem (mem ..) (one_mem _)) (d i)) (x ..), ?_⟩
    rw [e, mul_add, Fin.sum_univ_succ, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr! 2 with i
    rw [← mul_assoc, swap]; noncomm_ring

theorem aeval_row (h : HasGLCommutators L) (p : ℂ[X]) (i : Fin n) : aeval (L 0 0) (p.comp (X + C 1)) * L 0 i.succ = L 0 i.succ * aeval (L 0 0) p := by
  have swap : SemiconjBy (L 0 i.succ) (L 0 0) (L 0 0 + 1) := by
    rw [SemiconjBy, add_mul, eq_add_of_sub_eq' (h 0 0 0 i.succ)]; simp [(Fin.succ_ne_zero i).symm]
  rw [aeval_comp]
  induction p using Polynomial.induction_on' with
  | add _ _ x y => rw [map_add, add_mul, x, y, map_add, mul_add]
  | monomial j c => simp [← Algebra.smul_def, (swap.pow_right j).eq]

end

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem exists_relation (I : Ideal A) [Module.Finite ℂ (A ⧸ I)] (B : A[X]) (h : ∀ χ : A →ₐ[ℂ] ℂ, (∀ D ∈ I, χ D = 0) → χ (B.eval 0) ≠ 0) :
    ∃ Q : ℂ[X][X], Q.evalEval 0 0 = 1 ∧ ∀ c : ℂ, aeval (B.eval (algebraMap ℂ A c)) (Q.eval (C c)) ∈ I := by
  have unit : IsUnit (Ideal.Quotient.mk I (B.eval 0)) := by_contra fun no => by
    obtain ⟨J, max, mem⟩ := exists_max_ideal_of_mem_nonunits no
    let := Ideal.Quotient.field J
    refine h ((IsAlgClosed.lift (R := ℂ) (S := (A ⧸ I) ⧸ J)).comp ((Ideal.Quotient.mkₐ ℂ J).comp (Ideal.Quotient.mkₐ ℂ I))) (fun D m => ?_) ?_
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 m]
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 mem]
  obtain ⟨d, ρ, inj⟩ : ∃ (d : ℕ) (ρ : A ⧸ I →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ), Function.Injective ρ := ⟨_, _, Algebra.leftMulMatrix_injective (Module.finBasis ℂ (A ⧸ I))⟩
  obtain ⟨M, e⟩ : ∃ M : Matrix (Fin d) (Fin d) ℂ[X], ∀ c, M.map (eval c) = ρ (Ideal.Quotient.mkₐ ℂ I (B.eval (algebraMap ℂ A c))) := by
    clear * -
    induction B using Polynomial.induction_on' with
    | add _ _ x y => exact ⟨x.choose + y.choose, fun c => by rw [eval_add, map_add, map_add, ← x.choose_spec, ← y.choose_spec]; ext; exact eval_add⟩
    | monomial j a => exact ⟨(ρ (Ideal.Quotient.mkₐ ℂ I a)).map (monomial j), fun c => by
        rw [eval_monomial, ← map_pow, mul_comm, ← Algebra.smul_def, map_smul, map_smul]; ext; simp [mul_comm]⟩
  obtain ⟨Q, char⟩ : ∃ Q : ℂ[X][X], ∀ c, Q.eval (C c) = (M.map (eval c)).charpoly := ⟨Bivariate.swap M.charpoly, fun c => by
    rw [show M.map (eval c) = M.map (evalRingHom c) from rfl, Matrix.charpoly_map]
    exact congr($(show (evalRingHom (C c)).comp (Bivariate.swap (R := ℂ) : ℂ[X][X] →+* ℂ[X][X]) = mapRingHom (evalRingHom c) from
      by refine ringHom_ext' (ringHom_ext ?_ ?_) ?_ <;> simp [Bivariate.swap_apply]) M.charpoly)⟩
  have ne : Q.evalEval 0 0 ≠ 0 := fun z => ((Matrix.isUnit_iff_isUnit_det _).1 (unit.map ρ)).ne_zero <| by
    rw [evalEval, char, e, map_zero] at z
    rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero]; exact mul_eq_zero_of_right _ z
  refine ⟨C (C (Q.evalEval 0 0)⁻¹) * Q, by rw [evalEval_mul, evalEval_CC, inv_mul_cancel₀ ne], fun c => ?_⟩
  rw [eval_mul, map_mul]
  refine I.mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.1 (inj ?_))
  rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← aeval_algHom_apply, ← aeval_algHom_apply, char, e, Matrix.aeval_self_charpoly, map_zero]

end FormsAsCovers.Summit.Tempered.Mean
