import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.PolynomialGrowth
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Walk
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise NNReal
variable {E I J K : Type*} [NormedAddCommGroup E] [Fintype I] [Fintype J] [Fintype K] (u v w z : I → ℝ) {f : (I → ℝ) → ℝ}

variable (I) in
abbrev std : Measure (I → ℝ) := .pi fun _ => gaussianReal 0 1

theorem dot_self_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem map_dot : (std I).map (v ⬝ᵥ ·) = gaussianReal 0 (v ⬝ᵥ v).toNNReal := Measure.ext_of_charFun <| funext fun t => by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (dot_self_nonneg v), charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have := integral_fintype_prod_eq_prod (μ := fun _ => gaussianReal 0 1) fun i (x : ℝ) => Complex.exp ((t * v i : ℝ) * x * Complex.I)
  simp only [← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_sum] at this
  simpa [dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, sq, mul_assoc, mul_comm, mul_left_comm] using this

theorem exists_dot (ℓ : (I → ℝ) →L[ℝ] ℝ) : ∃ v, ⇑ℓ = (v ⬝ᵥ ·) := by
  classical exact ⟨_, funext fun x => (ℓ.1.pi_apply_eq_sum_univ x).trans (dotProduct_comm ..)⟩

instance : IsGaussian (std I) := isGaussian_of_map_eq_gaussianReal fun ℓ => let ⟨v, e⟩ := exists_dot ℓ; ⟨_, _, e ▸ map_dot v⟩

theorem integral_mulVec {A : Matrix I J ℝ} {B : Matrix I K ℝ} (h : A * Aᵀ = B * Bᵀ) (m : Measurable f) : ∫ x, f (A *ᵥ x) ∂std J = ∫ x, f (B *ᵥ x) ∂std K := by
  have a : Measurable (A *ᵥ ·) := Continuous.measurable (by fun_prop)
  have b : Measurable (B *ᵥ ·) := Continuous.measurable (by fun_prop)
  rw [← integral_map a.aemeasurable m.aestronglyMeasurable, ← integral_map b.aemeasurable m.aestronglyMeasurable]
  refine congrArg (integral · f) (Measure.ext_of_charFunDual (funext fun ℓ => ?_))
  obtain ⟨v, e⟩ := exists_dot ℓ
  simp only [charFunDual_eq_charFun_map_one, Measure.map_map ℓ.measurable a, Measure.map_map ℓ.measurable b]
  simp only [e, Function.comp_def, dotProduct_mulVec, map_dot]
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, h]

theorem integral_odd (m : Continuous f) (h : ∀ x, f (-x) = -f x) : ∫ x, f x ∂std I = 0 := by
  classical
  have := integral_mulVec (A := (-1 : Matrix I I ℝ)) (B := (1 : Matrix I I ℝ)) (by simp) m.measurable
  simp only [neg_mulVec, one_mulVec, h, integral_neg] at this; linarith

theorem integral_smul_add {a b c : ℝ} (h : a ^ 2 + b ^ 2 = c ^ 2) (m : Measurable f) :
    ∫ p, f (a • p.1 + b • p.2) ∂(std I).prod (std I) = ∫ x, f (c • x) ∂std I := by
  classical
  have := integral_mulVec (A := fromCols (a • (1 : Matrix I I ℝ)) (b • (1 : Matrix I I ℝ))) (B := c • (1 : Matrix I I ℝ))
    (by simp [transpose_fromCols, fromCols_mul_fromRows, smul_smul, ← add_smul, ← sq a, ← sq b, ← sq c, h]) m
  rw [← (measurePreserving_sumPiEquivProdPi fun _ : I ⊕ I => gaussianReal 0 1).integral_comp']
  simp only [fromCols_mulVec, smul_mulVec, one_mulVec] at this; exact this

theorem normal_moments (c : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 c = c ∧ ∫ x, x ^ 4 ∂gaussianReal 0 c = 3 * c ^ 2 := by
  let F (a b d e g t : ℝ) := (a + b * t + d * t ^ 2 + e * t ^ 3 + g * t ^ 4) * Real.exp (c * t ^ 2 / 2)
  have D a b d e : deriv (F a b d e 0) = F b (2 * d + c * a) (3 * e + c * b) (c * d) (c * e) := by
    ext t; simp (disch := fun_prop) only [F, deriv_fun_mul, deriv_fun_add, deriv_exp]; simp; ring
  have M n : ∫ x, x ^ n ∂gaussianReal 0 c = iteratedDeriv n (F 1 0 0 0 0) 0 := by
    simpa [F, mgf_id_gaussianReal] using (iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 c) (by simp) n).symm
  simp only [M, iteratedDeriv_succ, iteratedDeriv_zero, D, mul_zero, add_zero]; simp [F]; ring

theorem integral_dot_pow (n : ℕ) : ∫ x, (v ⬝ᵥ x) ^ n ∂std I = ∫ x, x ^ n ∂gaussianReal 0 (v ⬝ᵥ v).toNNReal := by
  rw [← map_dot, integral_map (by fun_prop) (by fun_prop)]

theorem integral_dot_sq : ∫ x, (v ⬝ᵥ x) ^ 2 ∂std I = v ⬝ᵥ v := by simp [integral_dot_pow, normal_moments, dot_self_nonneg]
theorem integral_dot_four : ∫ x, (v ⬝ᵥ x) ^ 4 ∂std I = 3 * (v ⬝ᵥ v) ^ 2 := by simp [integral_dot_pow, normal_moments, dot_self_nonneg]

theorem wick_two : ∫ x, (u ⬝ᵥ x) * (v ⬝ᵥ x) ∂std I = u ⬝ᵥ v := by
  have e x : (u ⬝ᵥ x) * (v ⬝ᵥ x) = (((u + v) ⬝ᵥ x) ^ 2 - ((u - v) ⬝ᵥ x) ^ 2) / 4 := by simp; ring
  simp (disch := fun_prop) only [e, integral_div, mean_sub, integral_dot_sq]; simp [dotProduct_comm]; ring

theorem wick_four : ∫ x, (u ⬝ᵥ x) * (v ⬝ᵥ x) * ((w ⬝ᵥ x) * (z ⬝ᵥ x)) ∂std I = (u ⬝ᵥ v) * (w ⬝ᵥ z) + (u ⬝ᵥ w) * (v ⬝ᵥ z) + (u ⬝ᵥ z) * (v ⬝ᵥ w) := by
  have H (u v : I → ℝ) : ∫ x, (u ⬝ᵥ x) ^ 2 * (v ⬝ᵥ x) ^ 2 ∂std I = (u ⬝ᵥ u) * (v ⬝ᵥ v) + 2 * (u ⬝ᵥ v) ^ 2 := by
    have e x : (u ⬝ᵥ x) ^ 2 * (v ⬝ᵥ x) ^ 2 = (((u + v) ⬝ᵥ x) ^ 4 + ((u - v) ⬝ᵥ x) ^ 4 - 2 * ((u ⬝ᵥ x) ^ 4 + (v ⬝ᵥ x) ^ 4)) / 12 := by simp; ring
    simp (disch := fun_prop) only [e, integral_div, mean_sub, mean_add, integral_const_mul, integral_dot_four]; simp [dotProduct_comm v u]; ring
  have e x : (u ⬝ᵥ x) * (v ⬝ᵥ x) * ((w ⬝ᵥ x) * (z ⬝ᵥ x)) =
      (((u + v) ⬝ᵥ x) ^ 2 - ((u - v) ⬝ᵥ x) ^ 2) * (((w + z) ⬝ᵥ x) ^ 2 - ((w - z) ⬝ᵥ x) ^ 2) / 16 := by simp; ring
  simp (disch := fun_prop) only [e, integral_div, sub_mul, mul_sub, mean_sub, H]; simp [dotProduct_comm v u, dotProduct_comm z w]; ring

def frame (x : I × K → ℝ) : Matrix I K ℝ := of fun i a => x (i, a)

@[fun_prop] theorem Tame.frame {x : E → I × K → ℝ} (h : Tame x) : Tame fun y => frame (x y) := .linear (ℓ := Walk.frame) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h

variable (I K) in
theorem exists_rows [DecidableEq I] : ∃ r : (K → ℝ) → I → I × K → ℝ,
    (∀ x s i, (frame x *ᵥ s) i = r s i ⬝ᵥ x) ∧ ∀ s t i j, r s i ⬝ᵥ r t j = if i = j then s ⬝ᵥ t else 0 :=
  ⟨fun s i p => if i = p.1 then s p.2 else 0, by simp [frame, mulVec, dotProduct, Fintype.sum_prod_type, mul_comm], by simp [dotProduct, Fintype.sum_prod_type]⟩

theorem integral_frame (s : K → ℝ) (m : Measurable f) : ∫ x, f (frame x *ᵥ s) ∂std (I × K) = ∫ x, f (√(s ⬝ᵥ s) • x) ∂std I := by
  classical
  obtain ⟨r, p, q⟩ := exists_rows I K
  have e x : frame x *ᵥ s = of (r s) *ᵥ x := funext (p x s)
  simpa [e, smul_mulVec] using integral_mulVec (A := of (r s)) (B := √(s ⬝ᵥ s) • (1 : Matrix I I ℝ))
    (ext fun i j => (q s s i j).trans (by simp [one_apply, dot_self_nonneg])) m

theorem form_eq (g : Matrix I I ℝ) : u ⬝ᵥ g *ᵥ v = ∑ p : I × I, g p.1 p.2 * (u p.1 * v p.2) := by
  simp [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type, mul_left_comm]

theorem integral_frame_form (g : Matrix I I ℝ) (s t : K → ℝ) : ∫ x, (frame x *ᵥ s) ⬝ᵥ g *ᵥ (frame x *ᵥ t) ∂std (I × K) = (s ⬝ᵥ t) * g.trace := by
  classical
  obtain ⟨r, p, q⟩ := exists_rows I K
  simp only [form_eq, p]
  rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]
  simp only [integral_const_mul, wick_two, q]; simp [Fintype.sum_prod_type, trace, Finset.mul_sum, mul_comm]

theorem wick (g h : Matrix I I ℝ) (s t s' t' : K → ℝ) :
    ∫ x, ((frame x *ᵥ s) ⬝ᵥ g *ᵥ (frame x *ᵥ t)) * ((frame x *ᵥ s') ⬝ᵥ h *ᵥ (frame x *ᵥ t')) ∂std (I × K) =
      (s ⬝ᵥ t) * (s' ⬝ᵥ t') * (g.trace * h.trace) + (s ⬝ᵥ s') * (t ⬝ᵥ t') * (g * hᵀ).trace + (s ⬝ᵥ t') * (t ⬝ᵥ s') * (g * h).trace := by
  classical
  obtain ⟨r, p, q⟩ := exists_rows I K
  simp only [form_eq, p, Finset.sum_mul_sum, mul_mul_mul_comm (g _ _) _ (h _ _), ← Fintype.sum_prod_type']
  rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]
  simp only [integral_const_mul, wick_four, q, mul_add, Finset.sum_add_distrib]
  congr 1; congr 1
  all_goals simp [Fintype.sum_prod_type, trace, Matrix.mul_apply, ← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem integral_frame_unit (m : Continuous f) : ∫ x, f x ∂std I = ∫ x, f (frame x *ᵥ 1) ∂std (I × Unit) := by
  rw [integral_frame _ m.measurable]; simp

theorem integral_form (g : Matrix I I ℝ) : ∫ x, x ⬝ᵥ g *ᵥ x ∂std I = g.trace := by rw [integral_frame_unit (by fun_prop), integral_frame_form]; simp

theorem integral_form_sq {g : Matrix I I ℝ} (h : g.IsSymm) : ∫ x, (x ⬝ᵥ g *ᵥ x) ^ 2 ∂std I = g.trace ^ 2 + 2 * (g * g).trace := by
  simp only [sq]; rw [integral_frame_unit (by fun_prop), wick]; simp [h.eq]; ring

end GaussianFoundations.Points.Construction.Plane.Walk
