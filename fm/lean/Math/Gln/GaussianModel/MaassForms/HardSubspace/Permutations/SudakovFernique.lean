import Mathlib

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open MeasureTheory ProbabilityTheory Finset WithLp
variable {ν : Type*} [Fintype ν] {v : ν → ℝ} {φ : (ν → ℝ) → ℝ} {q : ℝ}

variable (ν) in
abbrev gauss : Measure (ν → ℝ) := .pi fun _ => gaussianReal 0 1

theorem integral_gauss (f : (ν → ℝ) → ℝ) : ∫ x, f x ∂gauss ν = ∫ x, f (ofLp x) ∂stdGaussian (EuclideanSpace ℝ ν) := by
  rw [← map_pi_eq_stdGaussian]; exact (integral_map_equiv (MeasurableEquiv.toLp 2 (ν → ℝ)) fun x => f (ofLp x)).symm

theorem dot_eq_inner (v : ν → ℝ) (x : EuclideanSpace ℝ ν) : v ⬝ᵥ ofLp x = inner ℝ (toLp 2 v) x := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem memLp_dot (v : ν → ℝ) : MemLp (v ⬝ᵥ ·) 2 (gauss ν) :=
  memLp_finsetSum _ fun k _ => ((memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ k)).const_mul _

theorem integral_dot_sq (v : ν → ℝ) : ∫ x, (v ⬝ᵥ x) ^ 2 ∂gauss ν = ∑ k, v k ^ 2 := by
  have := variance_dual_stdGaussian (innerSL ℝ (toLp 2 v))
  rw [variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian _), innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] at this
  simpa only [integral_gauss, dot_eq_inner, innerSL_apply_apply] using this

theorem integrable_dot_mul (v : ν → ℝ) (m : Measurable φ) (b : ∀ x, |φ x| ≤ q) : Integrable (fun x => v ⬝ᵥ x * φ x) (gauss ν) :=
  ((memLp_dot v).integrable one_le_two).mul_bdd m.aestronglyMeasurable (.of_forall b)

theorem integrable_eval_mul (k : ν) (m : Measurable φ) (b : ∀ x, |φ x| ≤ q) : Integrable (fun x => x k * φ x) (gauss ν) := by
  classical simpa using integrable_dot_mul (Pi.single k 1) m b

theorem integral_dot_mul_nonpos (h : ∀ x, ∀ t ≥ (0 : ℝ), φ (x + t • v) ≤ φ x) : ∫ x, v ⬝ᵥ x * φ x ∂gauss ν ≤ 0 := by
  rw [integral_gauss]; simp only [dot_eq_inner]
  set w : EuclideanSpace ℝ ν := toLp 2 v
  let r := (ℝ ∙ w)ᗮ.reflection
  let f (x : EuclideanSpace ℝ ν) := inner ℝ w x * φ (ofLp x)
  have p : MeasurePreserving r (stdGaussian _) (stdGaussian _) := ⟨r.continuous.measurable, stdGaussian_map r⟩
  by_cases i : Integrable f (stdGaussian _)
  swap; · exact (integral_undef i).le
  have l x : f x + f (r x) ≤ 0 := by
    have a : inner ℝ w (r x) = -inner ℝ w x := by
      rw [← r.inner_map_map w x, Submodule.reflection_orthogonalComplement_singleton_eq_neg]; simp
    have b : ofLp x = ofLp (r x) + (2 * (inner ℝ w x / ‖w‖ ^ 2)) • v := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]; ext; simp [w]; ring
    simp only [f, a]
    rcases le_total 0 (inner ℝ w x) with s | s
    · have := h (ofLp (r x)) (2 * (inner ℝ w x / ‖w‖ ^ 2)) (by positivity)
      rw [← b] at this; nlinarith
    · have := h (ofLp x) (-(2 * (inner ℝ w x / ‖w‖ ^ 2))) (by linarith [div_nonpos_of_nonpos_of_nonneg s (sq_nonneg ‖w‖)])
      rw [neg_smul, add_neg_eq_of_eq_add b] at this; nlinarith
  have := integral_nonpos (μ := stdGaussian _) l
  rw [integral_add i (g := fun x => f (r x)) (p.integrable_comp_of_integrable i), p.integral_comp r.toHomeomorph.measurableEmbedding] at this
  linarith

theorem integral_dot_mul_eq_zero (h : ∀ x (t : ℝ), φ (x + t • v) = φ x) : ∫ x, v ⬝ᵥ x * φ x ∂gauss ν = 0 :=
  (integral_dot_mul_nonpos fun x t _ => (h x t).le).antisymm <| by
    simpa [integral_neg] using integral_dot_mul_nonpos (v := v) (φ := fun x => -φ x) (by simp [h])

theorem integral_dot_mul (v : ν → ℝ) (m : Measurable φ) (b : ∀ x, |φ x| ≤ q) :
    ∫ x, v ⬝ᵥ x * φ x ∂gauss ν = ∑ k, v k * ∫ x, x k * φ x ∂gauss ν := by
  simp only [dotProduct, sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun k _ => (integrable_eval_mul k m b).const_mul _

theorem integral_dot_mul_le (v : ν → ℝ) (m : Measurable φ) (b : ∀ x, |φ x| ≤ q) {t : ℝ} (p : 0 < t) :
    ∫ x, v ⬝ᵥ x * φ x ∂gauss ν ≤ t * ∫ x, |φ x| ∂gauss ν + q / t * ∑ k, v k ^ 2 := by
  have i := (Integrable.of_bound (μ := gauss ν) m.aestronglyMeasurable q (.of_forall b)).abs.const_mul t
  have j := (memLp_dot v).integrable_sq.const_mul (q / t)
  rw [← integral_dot_sq, ← integral_const_mul, ← integral_const_mul, ← integral_add i j]
  refine integral_mono (integrable_dot_mul v m b) (i.add j) fun x => (le_abs_self _).trans ?_
  have : |v ⬝ᵥ x| - t ≤ |v ⬝ᵥ x| ^ 2 / t := (le_div_iff₀ p).2 (by nlinarith [sq_nonneg (|v ⬝ᵥ x| - t), abs_nonneg (v ⬝ᵥ x)])
  calc _ ≤ (t + |v ⬝ᵥ x| ^ 2 / t) * |φ x| := by rw [abs_mul]; gcongr; linarith
    _ = t * |φ x| + |φ x| / t * (v ⬝ᵥ x) ^ 2 := by rw [sq_abs]; ring
    _ ≤ _ := by beta_reduce; gcongr; exact b x

theorem integral_eval_mul_le (k : ν) (m : Measurable φ) (b : ∀ x, |φ x| ≤ q) : ∫ x, x k * φ x ∂gauss ν ≤ 2 * q := by
  classical
  have h := integral_dot_mul_le (Pi.single k 1) m b one_pos
  have := integral_mono_of_nonneg (μ := gauss ν) (.of_forall fun x => abs_nonneg (φ x)) (integrable_const q) (.of_forall b)
  simp [Pi.single_apply] at h this; linarith

theorem integral_eval_gauss (k : ν) : ∫ x, x k ∂gauss ν = 0 := by simp [integral_eval]

def meanPos : ℝ := ∫ t, max t 0 ∂gaussianReal 0 1

theorem meanPos_pos : 0 < meanPos := by
  have := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop) ((memLp_id_gaussianReal 1).integrable le_rfl).pos_part
    (fun _ => le_max_right ..) (by simp)

theorem integral_max_gauss (k : ν) : ∫ x, max (x k) 0 ∂gauss ν = meanPos :=
  integral_comp_eval (μ := fun _ : ν => gaussianReal 0 1) (f := fun t => max t 0) (by fun_prop)

end Maass.HardSubspace₂.Permutations
