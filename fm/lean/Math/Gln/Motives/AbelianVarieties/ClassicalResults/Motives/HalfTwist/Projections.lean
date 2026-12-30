import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Results.Clauses.AbelianVarieties.Representations.Eigenspaces

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix Complex NumberField Module
open MainClauses.AbelianCuspForms (part)
open MainClauses.AbelianCuspForms.TraceFormEigenspaces
open NumberField.ComplexEmbedding (conjugate)
open scoped Classical ComplexConjugate

namespace RiemannFormAverage
variable {F : Type} [Field F] [NumberField F] {N : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℚ F) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ)

def cplx : SquareMatrix₁₄ N ℝ →+* SquareMatrix₁₄ N ℂ := ofRealHom.mapMatrix

lemma cplx_apply (m : SquareMatrix₁₄ N ℝ) (i k) : cplx m i k = m i k := rfl

lemma cplx_inj : Function.Injective (cplx : SquareMatrix₁₄ N ℝ → SquareMatrix₁₄ N ℂ) := fun _ _ h => by
  ext i k; exact ofReal_injective (congrFun (congrFun h i) k)

lemma cplx_transpose (m : SquareMatrix₁₄ N ℝ) : cplx mᵀ = (cplx m)ᵀ := rfl

lemma cplx_smul (r : ℝ) (m : SquareMatrix₁₄ N ℝ) : cplx (r • m) = (r : ℂ) • cplx m := by
  ext i k; simp [cplx_apply]

lemma cplx_z (a : F) : cplx (rat ℝ (z a)) = Z ℂ z a := by
  ext i k; simp [cplx_apply, Z_apply]

lemma trace_cplx (m : SquareMatrix₁₄ N ℝ) : (cplx m).trace = (m.trace : ℝ) := by
  simp [Matrix.trace, cplx_apply]

lemma rat_mul (x y : SquareMatrix₁₄ N ℚ) : rat ℝ (x * y) = rat ℝ x * rat ℝ y := Matrix.map_mul (f := Rat.castHom ℝ)

lemma rat_transpose (x : SquareMatrix₁₄ N ℚ) : rat ℝ xᵀ = (rat ℝ x)ᵀ := rfl

lemma rat_inj : Function.Injective (rat ℝ : SquareMatrix₁₄ N ℚ → SquareMatrix₁₄ N ℝ) := fun _ _ h => by
  ext i k; exact Rat.cast_injective (α := ℝ) (congrFun (congrFun h i) k)

def bar : SquareMatrix₁₄ N ℂ →+* SquareMatrix₁₄ N ℂ := (starRingEnd ℂ).mapMatrix

lemma bar_apply (m : SquareMatrix₁₄ N ℂ) (i k) : bar m i k = conj (m i k) := rfl

lemma bar_cplx (m : SquareMatrix₁₄ N ℝ) : bar (cplx m) = cplx m := by
  ext i k; simp [bar_apply, cplx_apply]

lemma bar_smul (c : ℂ) (m : SquareMatrix₁₄ N ℂ) : bar (c • m) = conj c • bar m := by
  ext i k; simp [bar_apply]

lemma trace_bar (m : SquareMatrix₁₄ N ℂ) : (bar m).trace = conj m.trace := by
  simp [Matrix.trace, bar_apply]

lemma proj_eq (φ : F →+* ℂ) : proj b z φ = ∑ i, φ (b.traceDual i) • Z ℂ z (b i) := rfl

lemma bar_proj (φ : F →+* ℂ) : bar (proj b z φ) = proj b z (conjugate φ) := by
  simp only [proj_eq, map_sum, bar_smul, ← cplx_z, bar_cplx, ComplexEmbedding.conjugate_coe_eq]

omit [NumberField F] in
lemma conj_conj (φ : F →+* ℂ) : conjugate (conjugate φ) = φ := ComplexEmbedding.involutive_conjugate F φ

lemma sum_conj {M : Type} [AddCommMonoid M] (f : (F →+* ℂ) → M) : ∑ φ, f (conjugate φ) = ∑ φ, f φ :=
  Equiv.sum_comp (ComplexEmbedding.involutive_conjugate F).toPerm f

def fn (f : (F →+* ℂ) → ℂ) : SquareMatrix₁₄ N ℂ := ∑ φ, f φ • proj b z φ

lemma proj_fn (f : (F →+* ℂ) → ℂ) (φ) : proj b z φ * fn b z f = f φ • proj b z φ := by
  simp only [fn, Finset.mul_sum, Matrix.mul_smul, proj_mul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include b in
lemma ext_proj {x y : SquareMatrix₁₄ N ℂ} (h : ∀ φ : F →+* ℂ, proj b z φ * x = proj b z φ * y) : x = y := by
  rw [← one_mul x, ← one_mul y, ← sum_proj b z, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun φ _ => h φ

lemma Z_eq (a : F) : Z ℂ z a = fn b z fun φ => φ a := by
  rw [← mul_one (Z ℂ z a), ← sum_proj b z, Finset.mul_sum]
  simp only [Z_mul_proj, fn]

lemma proj_Z (a : F) (φ : F →+* ℂ) : proj b z φ * Z ℂ z a = φ a • proj b z φ := by
  rw [Z_eq b, proj_fn]

lemma coeff_real (f : (F →+* ℂ) → ℂ) (hf : ∀ φ, f (conjugate φ) = conj (f φ)) (a : F) :
    (((∑ φ : F →+* ℂ, f φ * φ a).re : ℝ) : ℂ) = ∑ φ : F →+* ℂ, f φ * φ a := by
  rw [← conj_eq_iff_re, map_sum, ← sum_conj fun φ => f φ * φ a]
  simp only [map_mul, hf, ComplexEmbedding.conjugate_coe_eq]

lemma exists_real (f : (F →+* ℂ) → ℂ) (hf : ∀ φ, f (conjugate φ) = conj (f φ)) :
    ∃ e ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a)), cplx e = fn b z f := by
  refine ⟨∑ i, (∑ φ : F →+* ℂ, f φ * φ (b.traceDual i)).re • rat ℝ (z (b i)),
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, rfl⟩), ?_⟩
  simp only [map_sum cplx, cplx_smul, coeff_real f hf, cplx_z, fn, proj_eq, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

lemma commute_span {j e : SquareMatrix₁₄ N ℝ} (h : ∀ a, Commute j (rat ℝ (z a))) (he : e ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a))) :
    Commute j e := by
  induction he using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => exact .zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx => exact hx.smul_right c

lemma commute_proj {j : SquareMatrix₁₄ N ℝ} (h : ∀ a, Commute j (rat ℝ (z a))) (φ : F →+* ℂ) : Commute (cplx j) (proj b z φ) := by
  rw [proj_eq]
  refine Commute.sum_right _ _ _ fun i _ => Commute.smul_right ?_ _
  rw [← cplx_z]
  exact (h _).map cplx

lemma isProj {j : SquareMatrix₁₄ N ℝ} (hj : j * j = -1) (h : ∀ a, Commute j (rat ℝ (z a))) (φ : F →+* ℂ) :
    LinearMap.IsProj (part z φ ⊓ Module.End.eigenspace (toLin' (j.map ((↑) : ℝ → ℂ))) I)
      (toLin' ((2⁻¹ : ℂ) • (proj b z φ - I • (proj b z φ * cplx j)))) := by
  have hJ : cplx j * cplx j = -1 := by rw [← map_mul, hj, map_neg, map_one]
  have hπ : proj b z φ * proj b z φ = proj b z φ := by rw [proj_mul, ite_eq_left rfl]
  have mem (x) : x ∈ part z φ ⊓ Module.End.eigenspace (toLin' (j.map ((↑) : ℝ → ℂ))) I ↔
      proj b z φ *ᵥ x = x ∧ cplx j *ᵥ x = I • x := by
    rw [Submodule.mem_inf, mem_part_iff b, Module.End.mem_eigenspace_iff, toLin'_apply]; rfl
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [mem, toLin'_apply, mulVec_mulVec, mulVec_mulVec, ← smul_mulVec]
    refine ⟨congrArg (· *ᵥ x) ?_, congrArg (· *ᵥ x) ?_⟩
    · rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, ← mul_assoc, hπ]
    · rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, ← mul_assoc, (commute_proj b z h φ).eq, mul_assoc, hJ, smul_comm I, smul_sub I,
        smul_smul, I_mul_I, mul_neg, mul_one, smul_neg, neg_smul, one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  · obtain ⟨h1, h2⟩ := (mem x).1 hx
    rw [toLin'_apply, smul_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h2, mulVec_smul, h1, smul_smul, I_mul_I, neg_smul,
      one_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

lemma sig_eq {j : SquareMatrix₁₄ N ℝ} (hj : j * j = -1) (h : ∀ a, Commute j (rat ℝ (z a))) (φ : F →+* ℂ) :
    (sig z j φ : ℂ) = 2⁻¹ * ((proj b z φ).trace - I * (proj b z φ * cplx j).trace) := by
  rw [sig, ← (isProj b z hj h φ).trace, trace_toLin'_eq, trace_smul, trace_sub, trace_smul, smul_eq_mul, smul_eq_mul]

lemma sig_conj {j : SquareMatrix₁₄ N ℝ} (hj : j * j = -1) (h : ∀ a, Commute j (rat ℝ (z a))) (φ : F →+* ℂ) :
    (sig z j (conjugate φ) : ℂ) = 2⁻¹ * ((proj b z φ).trace + I * (proj b z φ * cplx j).trace) := by
  rw [← map_natCast (starRingEnd ℂ), sig_eq b z hj h, ← bar_proj, ← bar_cplx j, ← map_mul, trace_bar, trace_bar, bar_cplx]
  simp [map_ofNat]

lemma sig_zero {j : SquareMatrix₁₄ N ℝ} (hj : j * j = -1) (h : ∀ a, Commute j (rat ℝ (z a))) {φ : F →+* ℂ} (h0 : sig z j φ = 0) :
    proj b z φ * cplx j = (-I) • proj b z φ := by
  have hp := isProj b z hj h φ
  rw [Submodule.finrank_eq_zero.1 h0] at hp
  have e : (2⁻¹ : ℂ) • (proj b z φ - I • (proj b z φ * cplx j)) = 0 :=
    toLin'.injective (by rw [map_zero]; exact LinearMap.ext fun x => hp.map_mem x)
  rw [smul_eq_zero_iff_right (by simp), sub_eq_zero] at e
  conv_rhs => rw [e]
  rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

lemma proj_conj [IsCMField F] (φ : F →+* ℂ) :
    ∑ i, φ (b.traceDual i) • Z ℂ z (IsCMField.complexConj F (b i)) = proj b z (conjugate φ) := by
  refine ext_proj b z fun χ => ?_
  simp only [Finset.mul_sum, Matrix.mul_smul, proj_Z, smul_smul, ← Finset.sum_smul, IsCMField.complexEmbedding_complexConj,
    ← ComplexEmbedding.conjugate_coe_eq, orth, proj_mul]
  by_cases e : χ = conjugate φ
  · rw [ite_eq_left e, ite_eq_left (by rw [e, conj_conj]), one_smul]
  · rw [ite_eq_right e, ite_eq_right (fun e' => e (by rw [e', conj_conj])), zero_smul]

end RiemannFormAverage
end AbelianMotives.ClassicalResults₂.HalfTwist₂
