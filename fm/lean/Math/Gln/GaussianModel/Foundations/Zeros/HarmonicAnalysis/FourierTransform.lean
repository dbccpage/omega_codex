import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.SchurOrthogonality
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Convolution

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} {A B : Z → ℝ}

section
variable {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ)

theorem frobenius_sq : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; simp

theorem trace_star_mul : (Mᴴ * M).trace = (‖M‖ ^ 2 : ℝ) := by
  rw [frobenius_sq, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']

theorem norm_trace_mul_le : ‖(M * N).trace‖ ≤ ‖M‖ * ‖N‖ := by
  have := Real.sum_mul_le_sqrt_mul_sqrt .univ (fun p : ι × ι => ‖M p.1 p.2‖) fun p => ‖Nᵀ p.1 p.2‖
  simp only [Fintype.sum_prod_type, ← frobenius_sq, Real.sqrt_sq, norm_nonneg, Matrix.frobenius_norm_transpose] at this
  exact (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => norm_mul_le ..).trans this

end

def halfMass (A : Z → ℝ) : ℝ := ∫ z, Real.exp (Z.pos z / 2) * |A z|

theorem halfMass_nonneg (A : Z → ℝ) : 0 ≤ halfMass A := integral_nonneg fun _ => by dsimp; positivity

theorem IsBdd.integrable_exp_mul (a : IsBdd A) (s : ℂ) {f : Z → ℂ} (c : Continuous f) :
    Integrable fun z => A z * Complex.exp (s * Z.pos z) * f z := by
  simpa [mul_assoc] using a.integrable_smul (μ := volume) (f := fun z => Complex.exp (s * Z.pos z) * f z) (by fun_prop)

namespace URep
variable (σ : URep Z) (s : ℂ) (t : ℝ)

def hat (A : Z → ℝ) : Matrix σ.ι σ.ι ℂ := matrixIntegral₂ volume fun z => (A z * Complex.exp (s * Z.pos z)) • σ.hom z

theorem hat_apply (A i j) : σ.hat s A i j = ∫ z, A z * Complex.exp (s * Z.pos z) * σ.hom z i j := rfl

theorem integrable_hat (a : IsBdd A) (i j) : Integrable fun z => ((A z * Complex.exp (s * Z.pos z)) • σ.hom z) i j :=
  a.integrable_exp_mul s (σ.continuous_entry i j)

@[simp] theorem hat_zero : σ.hat s 0 = 0 := by ext; simp [hat_apply]
@[simp] theorem hat_smul (c : ℝ) (A) : σ.hat s (c • A) = c • σ.hat s A := by ext; simp [hat_apply, mul_assoc, integral_const_mul]
@[simp] theorem hat_neg (A) : σ.hat s (-A) = -σ.hat s A := by ext; simp [hat_apply, integral_neg]

theorem hat_add (a : IsBdd A) (b : IsBdd B) : σ.hat s (A + B) = σ.hat s A + σ.hat s B := by
  ext i j; simpa [hat_apply, add_mul] using integral_add (σ.integrable_hat s a i j) (σ.integrable_hat s b i j)

theorem hat_sub (a : IsBdd A) (b : IsBdd B) : σ.hat s (A - B) = σ.hat s A - σ.hat s B := by simp [sub_eq_add_neg, σ.hat_add s a b.neg]

theorem hat_sum {κ : Type*} {S : Finset κ} {F : κ → Z → ℝ} (h : ∀ k ∈ S, IsBdd (F k)) : σ.hat s (∑ k ∈ S, F k) = ∑ k ∈ S, σ.hat s (F k) := by
  ext i j; simpa [hat_apply, Finset.sum_mul, Matrix.sum_apply] using integral_finsetSum S fun k m => σ.integrable_hat s (h k m) i j

theorem hat_transpose (A) : σ.hat s (transpose A) = (σ.hat (1 - conj s) A)ᴴ := by
  ext i j
  rw [hat_apply, ← integral_inv_eq_self, Matrix.conjTranspose_apply, hat_apply, Complex.star_def, ← integral_conj]
  congr with z
  simp [transpose, inv_apply, ← Complex.exp_conj, Flow.exp, sub_mul, Complex.exp_sub, Complex.exp_neg]; left; ring

theorem hat_transpose' (A) : σ.hat (1 / 2 + t * I) (transpose A) = (σ.hat (1 / 2 + t * I) A)ᴴ := by
  rw [hat_transpose]; congr 2; simp [map_ofNat]; ring

theorem hat_bar (A) : σ.bar.hat s A = (σ.hat (conj s) A).map conj := by
  ext; rw [hat_apply]; simp [hat_apply, ← integral_conj, ← Complex.exp_conj]

theorem hat_shift (a : IsBdd A) (z : Z) : σ.hat s (shift z A) = Complex.exp (s * Z.pos z) • (σ.hat s A * σ.hom z) := by
  ext i j
  rw [hat_apply, ← integral_mul_right_eq_self _ z, hat, matrixIntegral_mul (σ.integrable_hat s a), Matrix.smul_apply, matrixIntegral_apply, ← integral_smul]
  congr with y; simp [shift, mul_add, Complex.exp_add]; ring

theorem hat_leftShift₂ (a : IsBdd A) (z : Z) : σ.hat s (leftShift₂ z A) = Complex.exp (s * Z.pos z) • (σ.hom z * σ.hat s A) := by
  ext i j
  rw [hat_apply, ← integral_mul_left_eq_self _ z, hat, mul_matrixIntegral (σ.integrable_hat s a), Matrix.smul_apply, matrixIntegral_apply, ← integral_smul]
  congr with y; simp [leftShift₂, mul_add, Complex.exp_add]; ring

theorem hat_conv (a : IsBdd A) (b : IsBdd B) : σ.hat s (conv A B) = σ.hat s A * σ.hat s B := by
  ext i j
  have := integral_conv_smul a b (f := fun z => Complex.exp (s * Z.pos z) * σ.hom z i j) (by fun_prop)
  simp only [Complex.real_smul, ← mul_assoc] at this
  rw [hat_apply, this, hat, matrixIntegral_mul (σ.integrable_hat s a), matrixIntegral_apply]
  congr with x
  have := congr($(σ.hat_leftShift₂ s b x) i j)
  rw [hat_apply, ← integral_mul_left_eq_self _ x] at this
  simp only [leftShift₂, inv_mul_cancel_left] at this
  rw [this]; simp [mul_assoc]

theorem hat_eq_integral (a : IsBdd A) : σ.hat s A = ∫ z, A z • Complex.exp (s * Z.pos z) • σ.hom z := by
  ext i j
  refine .trans ?_ ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm (a.integrable_smul (by fun_prop)))
  exact integral_congr_ae (.of_forall fun _ => (mul_assoc ..).trans Complex.real_smul.symm)

theorem norm_hat_apply_le (a : IsBdd A) (i j) : ‖σ.hat (1 / 2 + t * I) A i j‖ ≤ halfMass A :=
  norm_integral_le_of_norm_le (a.abs.continuous_mul (by fun_prop)).integrable <| .of_forall fun z =>
    (norm_mul_le_of_le le_rfl (σ.norm_entry_le z i j)).trans (by simp [Complex.norm_exp, mul_comm, div_eq_mul_inv])

theorem continuous_hat (a : IsBdd A) : Continuous fun t : ℝ => σ.hat (1 / 2 + t * I) A := continuous_matrix fun i j =>
  continuous_of_dominated (fun _ => (σ.integrable_hat _ a i j).1) (fun _ => .of_forall fun _ => by simp [Complex.norm_exp])
    (σ.integrable_hat (1 / 2) a i j).norm (.of_forall fun _ => by dsimp; fun_prop)

def mean (c : Z → ℂ) : Matrix σ.ι σ.ι ℂ := .of fun i j => ∫ g, c g * σ.hom g i j ∂haar Z

theorem mean_apply (c i j) : σ.mean c i j = ∫ g, c g * σ.hom g i j ∂haar Z := rfl

theorem hat_pos_mul (φ : ℝ → ℝ) {c : Z → ℝ} (h : ∀ t z, c (Z.real t * z) = c z) :
    σ.hat s (fun z => φ (Z.pos z) * c z) = (∫ ξ : ℝ, φ ξ * Complex.exp (s * ξ)) • σ.mean (c ·) := by
  ext i j
  refine .trans ?_ (integral_pos_mul (c := fun z => c z * σ.hom z i j) _ (by simp [h]))
  rw [hat_apply]; congr with z; push_cast; ring

theorem Irreducible.mean_one {σ : URep Z} (h : σ.Irreducible) (n : σ.char ≠ 1) (c : ℂ) : σ.mean (fun _ => c) = 0 := by
  ext i j; simpa [mean_apply, integral_const_mul] using .inr (by simpa using h.schur_ne one_irreducible (by simpa) i j () ())

theorem norm_hom_mul (z) (M : Matrix σ.ι σ.ι ℂ) : ‖σ.hom z * M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, ← trace_star_mul, ← trace_star_mul,
    Matrix.conjTranspose_mul, conjTranspose_hom, mul_assoc, ← mul_assoc _ _ M, inv_mul, one_mul]

theorem norm_hat_mul_le (a : IsBdd A) (M : Matrix σ.ι σ.ι ℂ) : ‖σ.hat (1 / 2 + t * I) A * M‖ ≤ halfMass A * ‖M‖ := by
  rw [σ.hat_eq_integral _ a, ← integral_mul_const_of_integrable (a.integrable_smul (by fun_prop)), halfMass, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  simp [norm_smul, norm_hom_mul, Complex.norm_exp]; ring_nf

theorem trace_eq (a : IsBdd A) : trace σ.char t A = (σ.hat (1 / 2 + t * I) A).trace := by
  rw [hat, trace_matrixIntegral (σ.integrable_hat _ a)]; simp [trace, char]

theorem trace_transpose_conv (a : IsBdd A) : trace σ.char t (conv (transpose A) A) = (‖σ.hat (1 / 2 + t * I) A‖ ^ 2 : ℝ) := by
  rw [σ.trace_eq t (a.transpose.conv a), σ.hat_conv _ a.transpose a, hat_transpose', trace_star_mul]

theorem normSq_eq (a : IsBdd A) : normSq σ.char t A = ‖σ.hat (1 / 2 + t * I) A‖ ^ 2 := congr($(σ.trace_transpose_conv t a).re)

theorem normSq_eq_sum (a : IsBdd A) : normSq σ.char t A = ∑ i, ∑ j, ‖σ.hat (1 / 2 + t * I) A i j‖ ^ 2 := by rw [σ.normSq_eq t a, frobenius_sq]

end URep

section
variable (χ : Z → ℂ) (t c : ℝ) (A)

@[simp] theorem trace_zero : trace χ t 0 = 0 := by simp [trace]
@[simp] theorem trace_smul : trace χ t (c • A) = c * trace χ t A := by simp [trace, mul_assoc, integral_const_mul]
@[simp] theorem trace_neg : trace χ t (-A) = -trace χ t A := by simp [trace, integral_neg]
theorem trace_star : trace (star χ) (-t) A = conj (trace χ t A) := by simp [trace, ← integral_conj, ← Complex.exp_conj, map_ofNat]
@[simp] theorem normSq_zero : normSq χ t 0 = 0 := by simp [normSq]
@[simp] theorem normSq_smul : normSq χ t (c • A) = c ^ 2 * normSq χ t A := by simp [normSq, sq, mul_assoc]
@[simp] theorem normSq_neg : normSq χ t (-A) = normSq χ t A := by simp [normSq]
theorem normSq_star : normSq (star χ) (-t) A = normSq χ t A := by simp [normSq, trace_star]

theorem normSq_leftShift₂ (z : Z) : normSq χ t (leftShift₂ z A) = Z.exp z * normSq χ t A := by simp [normSq, transpose_leftShift₂, shift_conv, leftShift₂_leftShift₂]

end

namespace Irr
variable {χ : Z → ℂ} (h : χ ∈ Irr Z) (t : ℝ) (a : IsBdd A) (b : IsBdd B)
include h a

theorem trace_transpose : trace χ t (transpose A) = conj (trace χ t A) := by
  obtain ⟨σ, -, rfl⟩ := h; rw [σ.trace_eq t a, σ.trace_eq t a.transpose, σ.hat_transpose']; simp

theorem normSq_nonneg : 0 ≤ normSq χ t A := by obtain ⟨σ, -, rfl⟩ := h; rw [σ.normSq_eq t a]; positivity

theorem normSq_transpose : normSq χ t (transpose A) = normSq χ t A := by
  obtain ⟨σ, -, rfl⟩ := h; rw [σ.normSq_eq t a, σ.normSq_eq t a.transpose, σ.hat_transpose']; simp

theorem normSq_shift (z : Z) : normSq χ t (shift z A) = Z.exp z * normSq χ t A := by
  rw [← normSq_transpose h t (a.shift z), transpose_shift, normSq_smul, normSq_leftShift₂, normSq_transpose h t a, Z.exp_inv]; field_simp

theorem normSq_le : normSq χ t A ≤ (‖χ 1‖ * halfMass A) ^ 2 := by
  obtain ⟨σ, -, rfl⟩ := h
  rw [σ.normSq_eq_sum t a]
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (σ.norm_hat_apply_le t a i j) 2).trans_eq (by simp; ring)

include b

theorem trace_add : trace χ t (A + B) = trace χ t A + trace χ t B := by
  obtain ⟨σ, -, rfl⟩ := h; simp [σ.trace_eq t, a, b, a.add b, σ.hat_add]

theorem trace_sub : trace χ t (A - B) = trace χ t A - trace χ t B := by simp [sub_eq_add_neg, trace_add h t a b.neg]

theorem trace_conv_comm : trace χ t (conv A B) = trace χ t (conv B A) := by
  obtain ⟨σ, -, rfl⟩ := h; rw [σ.trace_eq t (a.conv b), σ.trace_eq t (b.conv a), σ.hat_conv _ a b, σ.hat_conv _ b a, Matrix.trace_mul_comm]

theorem norm_trace_conv_le : ‖trace χ t (conv A B)‖ ≤ √(normSq χ t A) * √(normSq χ t B) := by
  obtain ⟨σ, -, rfl⟩ := h; simp [σ.trace_eq t (a.conv b), σ.hat_conv, σ.normSq_eq, a, b, norm_trace_mul_le]

theorem normSq_add : normSq χ t (A + B) = normSq χ t A + normSq χ t B + 2 * (trace χ t (conv (transpose A) B)).re := by
  have := trace_transpose h t (a.transpose.conv b)
  rw [transpose_conv, transpose_transpose] at this
  simp (disch := apply_rules [IsBdd.add, IsBdd.conv, IsBdd.transpose]) only [normSq, transpose_add, add_conv, conv_add, trace_add h, this]
  simp; ring

theorem sqrt_normSq_add_le : √(normSq χ t (A + B)) ≤ √(normSq χ t A) + √(normSq χ t B) := by
  obtain ⟨σ, -, rfl⟩ := h; simp [σ.normSq_eq, σ.hat_add, a, b, a.add b, norm_add_le]

theorem normSq_conv_le : normSq χ t (conv A B) ≤ normSq χ t A * normSq χ t B := by
  obtain ⟨σ, -, rfl⟩ := h; simp only [σ.normSq_eq, σ.hat_conv, a, b, a.conv b, ← mul_pow]; gcongr; exact norm_mul_le ..

theorem normSq_conv_le_right : normSq χ t (conv A B) ≤ halfMass A ^ 2 * normSq χ t B := by
  obtain ⟨σ, -, rfl⟩ := h; simp only [σ.normSq_eq, σ.hat_conv, a, b, a.conv b, ← mul_pow]; gcongr; exact σ.norm_hat_mul_le t a _

end Irr
end GaussianFoundations.Zeros
