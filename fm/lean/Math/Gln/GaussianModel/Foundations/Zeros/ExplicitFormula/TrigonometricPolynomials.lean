import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Mollifiers
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Mean

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function ComplexConjugate
open Complex (I)
open Finsupp (single)
variable {Z : Flow} {𝓔 : Energy Z} {A B F G : Z → ℝ} {w v : ℝ → ℝ}

theorem Central.leftShift_eq_shift_of_central (h : Central B) (z) : leftShift₂ z B = shift z B := funext fun _ => h ..

theorem Central.conv (a : Central A) (b : Central B) : Central (conv A B) := fun x y => by
  have : Zeros.leftShift₂ x⁻¹ (Zeros.conv A B) = shift x⁻¹ (Zeros.conv A B) := by rw [← leftShift₂_conv, a.leftShift_eq_shift_of_central, shift_conv, b.leftShift_eq_shift_of_central, conv_shift]
  simpa [Zeros.leftShift₂, shift] using congrFun this y

theorem Central.hat (h : Central B) (b : IsBdd B) {σ : URep Z} (i : σ.Irreducible) (s) : σ.hat s B = ((σ.hat s B).trace / σ.dim) • 1 :=
  i.eq_smul_one fun z => smul_right_injective _ (Complex.exp_ne_zero (s * Z.pos z)) <| by
    simp only [← σ.hat_shift s b, ← σ.hat_leftShift₂ s b, h.leftShift_eq_shift_of_central]

@[ext] structure Mode (Z : Flow) where
  χ : Z → ℂ
  t : ℝ
  irr : χ ∈ Irr Z

namespace Mode
variable (π ρ : Mode Z)

def plain (t : ℝ) : Mode Z := ⟨1, t, one_mem_irr⟩
def bar : Mode Z := ⟨star π.χ, -π.t, Irr.star π.irr⟩
def char (z : Z) : ℂ := Complex.exp (π.t * Z.pos z * I) * π.χ z

def e (z : Z) : ℂ := π.χ 1 * π.char z⁻¹

abbrev tr := trace π.χ π.t
abbrev sq := normSq π.χ π.t

def val (B : Z → ℝ) : ℂ := π.tr B / π.χ 1

@[simp] theorem bar_bar : π.bar.bar = π := by simp [bar]
theorem dim_ne : π.χ 1 ≠ 0 := by obtain ⟨σ, i, e⟩ := π.irr; simpa [← e] using (URep.Irreducible.dim_pos i).ne'
@[simp] theorem conj_dim : conj (π.χ 1) = π.χ 1 := by rw [← Irr.inv π.irr, inv_one]
@[simp] theorem bar_dim : π.bar.χ 1 = π.χ 1 := π.conj_dim
@[fun_prop] theorem continuous_char : Continuous π.char := by have := Irr.continuous π.irr; unfold char; fun_prop
@[fun_prop] theorem continuous_e : Continuous π.e := by unfold e; fun_prop
theorem central : Central π.char := fun x y => by simp [char, Irr.comm π.irr x, add_comm]
theorem central_e : Central π.e := fun x y => by simp [e, π.central x⁻¹]
theorem bar_char (z) : π.bar.char z = π.char z⁻¹ := by simp [char, bar, Irr.inv π.irr]
theorem conj_char (z) : conj (π.char z) = π.char z⁻¹ := by simp [char, Irr.inv π.irr, ← Complex.exp_conj]
theorem bar_e (z) : π.bar.e z = conj (π.e z) := by simp [e, bar_char, conj_char]
theorem bar_tr (A) : π.bar.tr A = conj (π.tr A) := trace_star ..
theorem bar_sq (A) : π.bar.sq A = π.sq A := normSq_star ..
theorem plain_e (t) (z : Z) : (plain t).e z = Complex.exp (-(t * Z.pos z * I)) := by simp [e, char, plain]

theorem norm_e_le (z) : ‖π.e z‖ ≤ ‖π.χ 1‖ * ‖π.χ 1‖ := by
  obtain ⟨σ, -, h⟩ := π.irr
  exact norm_mul_le_of_le le_rfl (by simpa [char, Complex.norm_exp, ← h] using σ.norm_char_le _)

theorem tr_eq (A) : π.tr A = ∫ z, (half z * A z : ℝ) * π.char z := by
  unfold tr trace; congr 1; ext z; simp [half, char, add_mul, Complex.exp_add]; ring_nf

theorem integral_char (h : Central B) (b : IsBdd B) (y) : ∫ z, B z * π.char (z * y) = (∫ z, B z * π.char z) / π.χ 1 * π.char y := by
  obtain ⟨σ, i, e⟩ := π.irr
  have k (y) : ∫ z, B z * π.char (z * y) = Complex.exp (π.t * Z.pos y * I) * (σ.hat (π.t * I) B * σ.hom y).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, σ.hat_apply, ← integral_mul_const, ← Fintype.sum_prod_type']
    rw [← integral_finsetSum _ fun _ _ => (b.integrable_exp_mul _ (σ.continuous_entry ..)).mul_const _, ← integral_const_mul]
    congr 1; ext z
    simp [char, ← e, URep.char, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, mul_add, add_mul, Complex.exp_add]
    ring_nf
  have o := k 1
  simp only [mul_one] at o
  rw [k, h.hat b i, o]; simp [char, ← e, mul_left_comm]; exact .inl rfl

theorem tr_conv (a : IsBdd A) (b : IsBdd B) (h : Central B) : π.tr (conv A B) = π.val B * π.tr A := by
  obtain ⟨σ, i, e⟩ := π.irr
  simp only [val, tr, ← e, σ.trace_eq _ a, σ.trace_eq _ b, σ.trace_eq _ (a.conv b), σ.hat_conv _ a b]
  conv_lhs => rw [h.hat b i]
  simp

theorem tendsto_val (𝓔 : Energy Z) : Tendsto π.val (mollifierFilter 𝓔) (𝓝 1) := by
  convert (tendsto_mollifierFilter 𝓔 π.continuous_char).div_const (π.χ 1) using 2
  · rw [val, tr_eq]; rfl
  · simp [char, π.dim_ne]

theorem exists_mollifierFilter (𝓔 : Energy Z) : ∃ β, IsMollifier 𝓔 β ∧ π.val β ≠ 0 :=
  ((eventually_mollifierFilter 𝓔 univ_mem).and ((π.tendsto_val 𝓔).eventually_ne one_ne_zero)).exists.imp fun _ h => ⟨h.1.2, h.2⟩

open scoped Classical in
theorem tendsto_mean : Tendsto (mean · fun z => ρ.e z * π.char z) flat (𝓝 (if ρ = π then π.χ 1 else 0)) := by
  convert mean_exp (π.t - ρ.t) (V := fun z => ρ.χ 1 * (π.χ z * conj (ρ.χ z))) (by simp [Irr.real_mul π.irr, Irr.real_mul ρ.irr]) using 2
  · congr 1; ext z; simp [e, char, Irr.inv ρ.irr, sub_eq_add_neg, add_mul, Complex.exp_add]; ring
  · rw [integral_const_mul, Irr.orthonormal π.irr ρ.irr, Mode.ext_iff]; grind

end Mode

def HasTrigCoefficients (c : Mode Z →₀ ℂ) (F : Z → ℝ) : Prop := ∀ z, (F z : ℂ) = c.linearCombination ℂ (·.e z)

def weightedProfile (w : ℝ → ℝ) (F : Z → ℝ) (z : Z) : ℝ := (half z)⁻¹ * F z * w (Z.pos z)

@[simp] theorem weightedProfile_zero : weightedProfile 0 F = 0 := by ext; simp [weightedProfile]
theorem weightedProfile_add : weightedProfile (w + v) F = weightedProfile w F + weightedProfile v F := by ext; simp [weightedProfile, mul_add]
theorem weightedProfile_smul (s : ℝ) : weightedProfile (s • w) F = s • weightedProfile w F := by ext; simp [weightedProfile, mul_left_comm]

theorem IsFlat.weightedProfile_nonneg {L r} (h : IsFlat L r w) (p : 0 ≤ F) : 0 ≤ weightedProfile w F :=
  fun z => mul_nonneg (mul_nonneg (inv_pos.2 (half_pos' z)).le (p z)) (h.nonneg _)

namespace HasTrigCoefficients
variable {c d : Mode Z →₀ ℂ}

theorem const (r : ℝ) : HasTrigCoefficients (single (.plain 0) r) fun _ : Z => r := by simp [HasTrigCoefficients, Mode.plain_e]

theorem re (π : Mode Z) (a : ℂ) : HasTrigCoefficients (single π (a / 2) + single π.bar (conj a / 2)) fun z => (a * π.e z).re := fun z => by
  rw [Complex.re_eq_add_conj]; simp [π.bar_e]; ring

theorem of_symm (h : ∀ π : Mode Z, c π.bar = conj (c π)) : ∃ F, HasTrigCoefficients c F := by
  refine ⟨fun z => (c.linearCombination ℂ (Mode.e · z)).re, fun z => Complex.conj_eq_iff_re.1 ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_bijective _ (Involutive.bijective Mode.bar_bar) (by simp [h]) (by simp [h, Mode.bar_e])

variable (h : HasTrigCoefficients c F)
include h

theorem add (k : HasTrigCoefficients d G) : HasTrigCoefficients (c + d) (F + G) := fun z => by simp [h z, k z]
theorem eq (z) : (F z : ℂ) = ∑ π ∈ c.support, c π * π.e z := h z
theorem central : Central F := fun x y => Complex.ofReal_injective (by simp only [h.eq, Mode.central_e _ x])
theorem continuous : Continuous F := Complex.continuous_re.comp (f := fun z => (F z : ℂ)) (by simp only [h.eq]; fun_prop)

theorem exists_const : ∃ C : ℝ, 0 ≤ C ∧ 0 ≤ F + fun _ => C := by
  refine ⟨∑ π ∈ c.support, ‖c π‖ * (‖π.χ 1‖ * ‖π.χ 1‖), by positivity, fun z => neg_le_iff_add_nonneg.1 (abs_le.1 ?_).1⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h.eq]
  exact norm_sum_le_of_le _ fun π _ => norm_mul_le_of_le le_rfl (π.norm_e_le z)

theorem central_wave_function (w) : Central (weightedProfile w F) := fun x y => by simp only [weightedProfile, half, h.central x, Z.pos_mul, add_comm]
theorem isBdd {L r} (f : IsFlat L r w) : IsBdd (weightedProfile w F) := f.isBdd.continuous_mul (continuous_half_inv.mul h.continuous)

theorem mean_eq {L r} (f : IsFlat L r w) {V : Z → ℂ} (k : Continuous V) :
    mean w (fun z => F z * V z) = ∑ π ∈ c.support, c π * mean w fun z => π.e z * V z := by
  simp only [h.eq, Finset.sum_mul, ← mean_const_mul, mul_assoc]
  exact f.mean_sum _ (by fun_prop)

theorem tendsto_val (π : Mode Z) : Tendsto (fun w => π.val (weightedProfile w F)) flat (𝓝 (c π)) := by
  classical
  have := (tendsto_finsetSum c.support fun ρ _ => (π.tendsto_mean ρ).const_mul (c ρ)).div_const (π.χ 1)
  refine .congr' ((eventually_flat 0).mono fun w f => ?_) (this.mono_right (le_of_eq (congrArg _ ?_)))
  · beta_reduce
    rw [← h.mean_eq f π.continuous_char, Mode.val, π.tr_eq]
    simp [mean, weightedProfile, mul_assoc, mul_left_comm (F _ : ℂ)]
  · by_cases e : c π = 0 <;> simp [e, π.dim_ne]

end HasTrigCoefficients
end GaussianFoundations.Zeros.Formula
