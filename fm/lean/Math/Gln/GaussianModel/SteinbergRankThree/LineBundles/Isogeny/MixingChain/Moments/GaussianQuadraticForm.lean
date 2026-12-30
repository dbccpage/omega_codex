import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.KhintchineInequality
import Mathlib.Analysis.Matrix.Spectrum
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Moments
open MeasureTheory ProbabilityTheory Finset Matrix Questions WithLp
open Maass.HardSubspace₂.Permutations (gauss integral_gauss)
variable {ν : Type} [Fintype ν] {v : ℝ}

def fourth : ℝ := 70 * ∫ t, (t ^ 2 - 1) ^ 4 ∂gaussianReal 0 1

theorem fourth_nonneg : 0 ≤ fourth := by unfold fourth; positivity

theorem mean_eval (k : ν) {f : ℝ → ℝ} (m : Measurable f) : ∫ x, f (x k) ∂gauss ν = ∫ t, f t ∂gaussianReal 0 1 :=
  integral_comp_eval (μ := fun _ : ν => gaussianReal 0 1) m.aestronglyMeasurable

theorem mean_centred : ∫ t, t ^ 2 - 1 ∂gaussianReal 0 1 = 0 := by
  have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
  rw [integral_sub (f := fun t => t ^ 2) (memLp_id_gaussianReal 2).integrable_sq (by simp), this]; simp

theorem fourth_step (F h : ℝ) {l : ℝ} (p : 0 < v) (q : l ^ 2 ≤ v) :
    (l * h + F) ^ 4 ≤ (1 + l ^ 2 / (2 * v)) * F ^ 4 + 4 * (F ^ 3 * (l * h)) + 35 * v * l ^ 2 * h ^ 4 := by
  have := sub_nonneg.2 q
  refine sub_nonneg.1 (le_of_le_of_eq (b := l ^ 2 / (2 * v) * (F ^ 2 - 8 * v * h ^ 2) ^ 2 + 2 * (l * h * (F - l * h)) ^ 2 + 3 * (v - l ^ 2) * l ^ 2 * h ^ 4)
    (by positivity) (by field_simp; ring))

theorem fourth_diagonal (l : ν → ℝ) (p : 0 < v) (s : Finset ν) (h : ∑ i ∈ s, l i ^ 2 ≤ v) :
    ∫ x, (∑ i ∈ s, l i * (x i ^ 2 - 1)) ^ 4 ∂gauss ν ≤ fourth * v * ∑ i ∈ s, l i ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    simp only [sum_cons] at h ⊢
    have o : 0 ≤ ∑ i ∈ s, l i ^ 2 := by positivity
    have w : ∑ i ∈ s, l i ^ 2 ≤ v := by linarith [sq_nonneg (l a)]
    have z : ∫ x, (∑ i ∈ s, l i * (x i ^ 2 - 1)) ^ 3 * (l a * (x a ^ 2 - 1)) ∂gauss ν = 0 := by
      have := ((iIndepFun_pi (μ := fun _ : ν => gaussianReal 0 1) (X := fun i t => l i * (t ^ 2 - 1)) (by fun_prop)).indepFun_finsetSum_of_notMem
        (by fun_prop) n).comp (φ := (· ^ 3)) (by fun_prop) measurable_id
      simp only [Function.comp_def, Finset.sum_apply, id] at this
      rw [this.integral_fun_mul_eq_mul_integral (Measurable.aestronglyMeasurable (by fun_prop)) (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_const_mul, mean_eval a (f := (· ^ 2 - 1)) (by fun_prop), mean_centred]; simp
    refine (mean_le fun x => fourth_step (∑ i ∈ s, l i * (x i ^ 2 - 1)) (x a ^ 2 - 1) (l := l a) p (by linarith)).trans ?_
    rw [integral_add (by modest) (by modest), integral_add (by modest) (by modest), integral_const_mul, integral_const_mul, integral_const_mul, z,
      mean_eval a (f := fun t => (t ^ 2 - 1) ^ 4) (by fun_prop), show ∫ t, (t ^ 2 - 1) ^ 4 ∂gaussianReal 0 1 = fourth / 70 by simp [fourth]]
    grw [ih w]
    have e : l a ^ 2 / (2 * v) * (fourth * v * ∑ i ∈ s, l i ^ 2) = l a ^ 2 * fourth / 2 * ∑ i ∈ s, l i ^ 2 := by field_simp
    linarith [mul_le_mul_of_nonneg_left w (mul_nonneg (sq_nonneg (l a)) fourth_nonneg)]

theorem fourth_le {A : Matrix ν ν ℝ} (s : A.IsSymm) (t : A.trace = 0) (p : 0 < v) (h : ∑ i, ∑ j, A i j ^ 2 ≤ v) :
    ∫ x, (x ⬝ᵥ A *ᵥ x) ^ 4 ∂gauss ν ≤ fourth * v ^ 2 := by
  classical
  have H : A.IsHermitian := by simpa using s
  have z : ∑ i, H.eigenvalues i = 0 := by simpa [t] using H.trace_eq_sum_eigenvalues.symm
  have o i j : ofLp (H.eigenvectorBasis i) ⬝ᵥ ofLp (H.eigenvectorBasis j) = if j = i then 1 else 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using orthonormal_iff_ite.1 H.eigenvectorBasis.orthonormal j i
  have q : ∑ i, H.eigenvalues i ^ 2 ≤ v := by
    have e i : H.eigenvalues i ^ 2 = A *ᵥ H.eigenvectorBasis i ⬝ᵥ A *ᵥ H.eigenvectorBasis i := by simp [H.mulVec_eigenvectorBasis, o, sq]
    simp only [e, dotProduct]; rw [sum_comm]
    refine (sum_congr rfl fun i _ => ?_).trans_le h
    have := H.eigenvectorBasis.sum_sq_inner_left (toLp 2 (A i))
    rw [EuclideanSpace.real_norm_sq_eq] at this
    simpa [EuclideanSpace.inner_eq_star_dotProduct, sq, mulVec, dotProduct_comm] using this
  rw [integral_gauss, stdGaussian_eq_map_pi_orthonormalBasis H.eigenvectorBasis, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  refine le_trans (le_of_eq ?_) ((fourth_diagonal _ p _ q).trans (by have := fourth_nonneg; grw [q]; linarith))
  congr! 3 with x
  simp [mulVec_sum, mulVec_smul, H.mulVec_eigenvectorBasis, sum_dotProduct, dotProduct_sum, o, mul_sub, z]
  exact sum_congr rfl fun _ _ => by ring

theorem lower_le {f : (ν → ℝ) → ℝ} (m : Modest f) (p : 0 < v) (h : ∫ x, f x ^ 4 ∂gauss ν ≤ v ^ 4) {k : ℕ} (l : k ≤ 4) :
    ∫ x, |f x| ^ k ∂gauss ν ≤ 2 * v ^ k := by
  refine (mean_le (g := fun x => (1 + f x ^ 4 / v ^ 4) * v ^ k) fun x => ?_).trans ?_
  · rw [← div_le_iff₀ (by positivity), ← Even.pow_abs (by decide) (f x), ← div_pow, ← div_pow]
    rcases le_total (|f x| / v) 1 with h | h
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (by positivity) h) (by positivity)
    · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h l)
  rw [integral_mul_const, integral_add (by simp) (by modest), integral_div]
  grw [h]; norm_num [p.ne']
