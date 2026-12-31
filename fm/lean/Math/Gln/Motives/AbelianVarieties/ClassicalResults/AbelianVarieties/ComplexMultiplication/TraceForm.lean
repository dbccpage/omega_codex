import Mathlib.LinearAlgebra.Trace
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.DoubleCentraliser

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

theorem eq_zero_of_trace_pow_mul {n k : Type} [Fintype n] [DecidableEq n] [Field k] [CharZero k] (F b : Matrix n n k) (P : k[X])
    (hP : Squarefree P) (hF : aeval F P = 0) (hb : b ∈ Algebra.adjoin k {F}) (h : ∀ i : ℕ, (F ^ i * b).trace = 0) : b = 0 := by
  classical
  have h₁ : ∀ q : k[X], (aeval F q * b).trace = 0 := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_mul, trace_add, hp, hq, add_zero]
    | monomial i a => rw [aeval_monomial, mul_assoc, ← Algebra.smul_def, trace_smul, h, smul_zero]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, hp⟩ := hb
  replace hp : aeval F p = b := hp
  obtain ⟨r, hr⟩ := ((hP.squarefree_of_dvd (EuclideanDomain.gcd_dvd_right (p ^ 2) P)).dvd_pow_iff_dvd two_ne_zero).1
    (EuclideanDomain.gcd_dvd_left (p ^ 2) P)
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hr
  generalize EuclideanDomain.gcdA (p ^ 2) P = u at hr
  generalize EuclideanDomain.gcdB (p ^ 2) P = v at hr
  have e₁ : aeval F (u * r * p) * b = b := by
    have : u * r * p * p = p - P * (v * r) := by linear_combination -hr
    rw [← hp, ← map_mul, this, map_sub, map_mul, hF, zero_mul, sub_zero]
  have e₂ : aeval F (u * r * p) * aeval F (u * r * p) = aeval F (u * r * p) := by
    have : u * r * p * (u * r * p) = u * r * p - P * (v * r * u * r) := by linear_combination (-u * r) * hr
    rw [← map_mul, this, map_sub, map_mul (aeval F) P, hF, zero_mul, sub_zero]
  have e₃ : (aeval F (u * r * p)).trace = 0 := by rw [map_mul, hp, h₁]
  generalize aeval F (u * r * p) = e at e₁ e₂ e₃
  have e₄ : IsIdempotentElem (toLin' e : Module.End k (n → k)) := by
    change toLin' e ∘ₗ toLin' e = toLin' e
    rw [← toLin'_mul, e₂]
  have e₅ : toLin' e = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero e₄ (by rw [trace_toLin'_eq, e₃])
  rw [← e₁, toLin'.map_eq_zero_iff.1 e₅, zero_mul]

theorem aTrace : ATrace := by
  intro g F P k _ _ t hP hF ht h
  have pw : ∀ (K : Type) [Field K] (i : ℕ), intMat K F ^ i = intMat K (F ^ i) := fun K _ i =>
    (map_pow (Int.castRingHom K).mapMatrix F i).symm
  have h₁ : ∀ φ : k →ₗ[ℚ] ℚ, t.map φ ∈ Algebra.adjoin ℚ {intMat ℚ F} := fun φ => by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
    obtain ⟨p, hp⟩ := ht
    replace hp : aeval (intMat k F) p = t := hp
    rw [← hp]
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.map_add _ (map_add φ)]; exact add_mem hp hq
    | monomial i a =>
      have e : (aeval (intMat k F) (monomial i a)).map φ = φ a • intMat ℚ F ^ i := by
        rw [aeval_monomial, ← Algebra.smul_def, pw, pw]
        ext x y
        simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← zsmul_eq_mul', map_zsmul]
      rw [e]
      exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ (intMat ℚ F)) i) (φ a)
  choose q hq using h
  have h₂ : ∀ (φ : k →ₗ[ℚ] ℚ) (i : ℕ), (intMat ℚ F ^ i * t.map φ).trace = q i * φ 1 := fun φ i => by
    have e : intMat ℚ (F ^ i) * t.map φ = (intMat k (F ^ i) * t).map φ := (map_intMat_mul φ.toAddMonoidHom _ t).symm
    rw [pw, e, ← pw, ← smul_eq_mul (q i), ← map_smul, Rat.smul_one_eq_cast, ← hq]
    exact (map_sum φ _ _).symm
  obtain ⟨φ₀, h₀⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : k) ≠ 0)
  refine ⟨t.map φ₀, h₁ φ₀, ?_⟩
  ext x y
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  have e := eq_zero_of_trace_pow_mul (intMat ℚ F) (t.map φ - φ 1 • t.map φ₀) _ (hP.squarefree_map ℚ)
    (by rw [aeval_intMat, hF, intMat, Matrix.map_zero _ Int.cast_zero]) (sub_mem (h₁ φ) (Subalgebra.smul_mem _ (h₁ φ₀) _))
    fun i => by rw [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, h₂, h₂, h₀, smul_eq_mul]; ring
  have e' : φ (t x y) - φ 1 * φ₀ (t x y) = 0 := congrFun (congrFun e x) y
  rw [map_sub, map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul, smul_eq_mul, mul_comm, e']

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
