import Gln.GaussianModel.RankTwo.Automorphic.Vectors.UnipotentConvolution

noncomputable section
namespace Automorphic.Rankin
open NumberField Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero map_sub map_neg
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Vectors (Fn W IsVector rightBy)
open Tate (psi different tr)
open scoped Classical
open scoped Matrix.Norms.Operator FourierTransform

theorem norm_diff_le_deriv {K : ℝ} (N) {d : ℕ → ℝ → ℂ} (h : ∀ n t, HasDerivAt (d n) (d (n + 1) t) t) (l : ∀ t, ‖d N t‖ ≤ K) (t) :
    ‖(fwdDiff (1 : ℝ))^[N] (d 0) t‖ ≤ K := by
  induction N generalizing d with
  | zero => exact l t
  | succ N ih =>
    refine ih (d := fun n => fwdDiff 1 (d n)) (fun n t => ((h n _).comp_add_const t 1).sub (h n t)) fun t => ?_
    simpa [fwdDiff] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (h N t).hasDerivWithinAt) (fun t _ => l t)
      (Set.mem_univ t) (Set.mem_univ (t + 1))

theorem norm_diff_mul_le (N) {a b : ℝ → ℂ} {K L r : ℝ} (p : ∀ n ≤ N, ∀ t, ‖(fwdDiff (1 : ℝ))^[n] a t‖ ≤ K * r ^ n) (q : ∀ n ≤ N, ∀ t, ‖(fwdDiff (1 : ℝ))^[n] b t‖ ≤ L * r ^ n) (t) :
    ‖(fwdDiff (1 : ℝ))^[N] (fun t => a t * conj (b t)) t‖ ≤ K * L * (2 * r) ^ N := by
  induction N generalizing a b K L with
  | zero => simpa using norm_mul_le_of_le (p 0 le_rfl t) (q 0 le_rfl t)
  | succ N ih =>
    rw [Function.iterate_succ_apply, show fwdDiff 1 (fun t => a t * conj (b t)) = (fun t => fwdDiff 1 a t * conj (b (t + 1))) + fun t => a t * conj (fwdDiff 1 b t) by
      ext; simp [fwdDiff]; ring, fwdDiff_iter_add]
    refine (norm_add_le_of_le (ih (K := K * r) (L := L) (fun n l t => (p (n + 1) (by omega) t).trans_eq (by ring)) fun n l t => ?_)
      (ih (L := L * r) (fun n l => p n (by omega)) fun n l t => (q (n + 1) (by omega) t).trans_eq (by ring))).trans_eq (by ring)
    rw [fwdDiff_iter_comp_add]; exact q n (by omega) _

variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Vectors.Space f} {S : Finset (Place F)} {φ : Fn F} {K : ℕ → ℝ} {c : (mixedSpace F)ˣ}

theorem exists_slide_le (s : Vectors.Smooth φ) (n) : ∃ K ≥ 0, ∀ (g) (w x : mixedSpace F) (r : ℝ), (∀ j ≤ 2, ‖w * x ^ j‖ ≤ r) → ∀ t,
    ‖(fwdDiff (1 : ℝ))^[n] (fun t : ℝ => φ (g * archGL (lowerGL (t • w)) * archGL (upperRightHom x))) t‖ ≤ K * r ^ n := by
  obtain ⟨K, p, l⟩ := Vectors.der_pow_le φ n
  refine ⟨K * 4 ^ n, by positivity, fun g w x r h t => ?_⟩
  let X : Vectors.Mat F := !![-(w * x), -(w * x ^ 2); w, w * x]
  let c (t : ℝ) := (upperRightHom x)⁻¹ * (lowerGL (t • w) * upperRightHom x)
  have e (t : ℝ) : (c t).1 = 1 + t • X := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [c, X] <;> simp only [Algebra.smul_def] <;> ring
  have z : X * X = 0 := Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [X] <;> ring
  have b : ‖X‖ ≤ 4 * r := by
    have := h 0; have := h 1; have := h 2
    refine (Vectors.norm_mat_le X).trans ?_
    clear h l e z
    simp [X] at *; linarith
  have := norm_diff_le_deriv n (d := fun n t => (Vectors.der X ^ n) φ (g * archGL (upperRightHom x) * archGL (c t))) (fun n t => ?_) (fun t => l X _) t
  · grw [b, mul_pow, ← mul_assoc] at this
    simpa only [c, mul_assoc g, ← map_mul, mul_inv_cancel_left, pow_zero, Module.End.one_apply] using this
  rw [pow_succ']
  refine Vectors.Smooth.hasDerivAt (φ := (Vectors.der X ^ n) φ) ?_ (fun i j => ?_) _
  · cases n with
    | zero => exact s
    | succ n => rw [pow_succ']; exact Vectors.smooth_der X ((Vectors.der X ^ n) φ)
  simpa only [e, add_mul, smul_mul_assoc, z, smul_zero, add_zero, one_mul, one_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply] using
    ((hasDerivAt_id' t).smul_const (X i j)).const_add ((1 : Vectors.Mat F) i j)

def Gentle (K : ℕ → ℝ) (c : (mixedSpace F)ˣ) (φ : Fn F) : Prop :=
  ∀ n g w t, ‖(fwdDiff (1 : ℝ))^[n] (fun t : ℝ => φ (g * archGL (lowerGL (t • w)))) t‖ ≤ K n * ‖w * c.1 ^ 2‖ ^ n

theorem convex_gentle : Convex ℝ {φ | Gentle K c φ} := fun φ p φ' q a b i j e n g w t => by
  have := mem_closedBall_zero_iff.1 (convex_closedBall _ _ (mem_closedBall_zero_iff.2 (p n g w t)) (mem_closedBall_zero_iff.2 (q n g w t)) i j e)
  rwa [← Pi.smul_apply, ← Pi.smul_apply b, ← fwdDiff_iter_const_smul, ← fwdDiff_iter_const_smul, ← Pi.add_apply, ← fwdDiff_iter_add] at this

theorem Gentle.right (p : Gentle K c φ) {h : GA F} (e : map arch h = 1) (z : Circle) : Gentle K c ((z : ℂ) • rightBy h φ) := fun n g w t => by
  have := p n (g * h) w t
  rw [← one_mul ‖(_ : ℂ)‖, ← z.norm_coe, ← norm_smul, ← Pi.smul_apply, ← fwdDiff_iter_const_smul] at this
  simpa only [mul_assoc, ← archGL_comm e, BoundedContinuousFunction.smul_apply, Vectors.rightBy_apply, Pi.smul_def, z.norm_coe] using this

theorem Gentle.le (p : Gentle K c φ) (g) : ‖φ g‖ ≤ K 0 := by simpa using p 0 g 0 0

theorem exists_convolution (h : R.Has S φ) {μ : mixedSpace F → ℂ} (cont : Continuous μ) (i : ∀ n : ℕ, Integrable fun x => ‖x‖ ^ n * ‖μ x‖) :
    ∃ K, ∀ (c : (mixedSpace F)ˣ) (e), ‖c⁻¹.1‖ ≤ 1 → Gentle K c φ ∧ ∃ φ', R.Has S φ' ∧ Gentle K c φ' ∧
      (∀ k, map arch k = 1 → (∀ g, φ (g * k) = φ g) → ∀ g, φ' (g * k) = φ' g) ∧
      ∀ y, W φ' (diagonalGL y 1) = (∫ x, μ x * 𝐞 (tr (c.1 * (arch y.1 - e) * x))) * W φ (diagonalGL y 1) := by
  choose K p l using exists_slide_le h.smooth
  have int (n : ℕ) : Integrable fun x => (‖x‖ + 1) ^ n * ‖μ x‖ := by
    simp only [add_pow, one_pow, mul_one, Finset.sum_mul, mul_right_comm _ _ ‖μ _‖]
    exact integrable_finsetSum _ fun j _ => (i j).mul_const _
  refine ⟨fun n => K n * max 1 (∫ x, (‖x‖ + 1) ^ (2 * n) * ‖μ x‖), fun c e u => ?_⟩
  have le (n g w x) := l n g w (c.1 * x) ((‖x‖ + 1) ^ 2 * ‖w * c.1 ^ 2‖) fun j b => by
    obtain ⟨k, q⟩ := exists_add_of_le b
    rw [show w * (c.1 * x) ^ j = c⁻¹.1 ^ k * x ^ j * (w * c.1 ^ 2) by
      rw [q]; linear_combination (-w * (c.1 * x) ^ j) * (congr($c.inv_mul ^ k)).trans (one_pow k)]
    refine norm_mul_le_of_le ?_ le_rfl
    grw [norm_mul_le, norm_pow_le, norm_pow_le, u, one_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg x) (by simp) j).trans (pow_le_pow_right₀ (by simp) b)
  refine ⟨fun n g w t => ?_, ?_⟩
  · have := p n
    beta_reduce; grw [← le_max_left]
    simpa [-Matrix.GeneralLinearGroup.upperRightHom_apply] using le n g w 0 t
  let a := (archGL (diagonalGL c 1))⁻¹
  let k (x) := μ x * 𝐞 (tr (-(c.1 * e) * x))
  have ck : Continuous k := cont.mul (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop)))
  have nk (x) : ‖k x‖ = ‖μ x‖ := by simp [k]
  obtain ⟨φ', m, v, -, W'⟩ := (h.right (h := a) (by simp [a])).convolve ck.aestronglyMeasurable (by simpa only [nk] using i)
  replace v (g) : rightBy a⁻¹ φ' g = ∫ x, k x * φ (g * archGL (upperRightHom (c.1 * x))) := by
    simp only [v, Vectors.rightBy_apply, a, inv_inv, mul_assoc g, ← map_inv, ← map_mul, diagonalGL_mul_upper, mul_inv_cancel_right, inv_one, mul_one]
  refine ⟨rightBy a⁻¹ φ', m.right (by simp [a]), fun n g w t => ?_, fun k e z g => ?_, fun y => ?_⟩
  · have j (g) : Integrable fun x => k x * φ (g * archGL (upperRightHom (c.1 * x))) :=
      ((integrable_norm_iff ck.aestronglyMeasurable).1 (by simpa [nk] using i 0)).mul_bdd (φ.continuous.comp (continuous_const.mul (continuous_archGL.comp
        (Matrix.GeneralLinearGroup.continuous_upperRightHom.comp (by fun_prop))))).aestronglyMeasurable (.of_forall fun _ => φ.norm_coe_le_norm _)
    have : (fwdDiff (1 : ℝ))^[n] (fun t : ℝ => rightBy a⁻¹ φ' (g * archGL (lowerGL (t • w)))) t =
        ∫ x, k x * (fwdDiff (1 : ℝ))^[n] (fun t : ℝ => φ (g * archGL (lowerGL (t • w)) * archGL (upperRightHom (c.1 * x)))) t := by
      simp only [fwdDiff_iter_eq_sum_shift, v, zsmul_eq_mul, Finset.mul_sum, mul_left_comm (k _)]
      simp only [integral_finsetSum _ fun _ _ => (j _).const_mul _, integral_const_mul]
    rw [this]
    refine (norm_integral_le_of_norm_le (((int (2 * n)).const_mul (K n)).mul_const (‖w * c.1 ^ 2‖ ^ n)) (.of_forall fun x => ?_)).trans ?_
    · grw [norm_mul, nk, le, mul_pow, pow_mul]; apply le_of_eq; ring
    have := p n
    beta_reduce; grw [integral_mul_const, integral_const_mul, ← le_max_right]
  · simp only [v, mul_assoc g, ← archGL_comm e]; simp only [← mul_assoc, z]
  simp only [Vectors.W_rightBy, Vectors.rightBy_apply, a, inv_inv] at W' ⊢
  have q : diagonalGL y 1 * archGL (diagonalGL c 1) = diagonalGL (y * archIdele c) 1 := by simp [archGL_diagonal, diagonalGL_mul]
  rw [q, W', ← q, mul_inv_cancel_right]
  congr 2 with x
  rw [mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← map_add, Units.val_mul, map_mul, arch_archIdele]; congr 4; ring

end Automorphic.Rankin
