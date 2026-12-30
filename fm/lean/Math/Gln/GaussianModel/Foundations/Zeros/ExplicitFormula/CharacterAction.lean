import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.TrigonometricPolynomials
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.DiscreteSpectrum

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped FourierTransform
variable {Z : Flow} {χ p : Z → ℂ} {a b : ℝ → ℂ} {β : Z → ℝ}

def lift (p : Z → ℂ) (a : ℝ → ℂ) (z : Z) : ℝ := (half z)⁻¹ * (a (Z.pos z) * p z).re

def idem (χ : Z → ℂ) (z : Z) : ℂ := χ 1 * χ z⁻¹

theorem lift_add : lift p (a + b) = lift p a + lift p b := by ext; simp only [lift, Pi.add_apply, add_mul, Complex.add_re, mul_add]
theorem lift_neg : lift p (-a) = -lift p a := by ext; simp only [lift, Pi.neg_apply, neg_mul, Complex.neg_re, mul_neg]

theorem IsContinuousCompactSupport.isBdd (h : IsContinuousCompactSupport a) (c : Continuous p) : IsBdd (lift p a) := have := h.1
  .continuous_mul (.of_continuous (by fun_prop) (((hasCompactSupport_comp_pos h.2).mul_right (f' := p)).comp_left Complex.zero_re)) continuous_half_inv

theorem IsContinuousCompactSupport.integrable_mul (h : IsContinuousCompactSupport a) (c : Continuous p) : Integrable fun z => a (Z.pos z) * p z :=
  ((h.1.comp Z.continuous_pos).mul c).integrable_of_hasCompactSupport (hasCompactSupport_comp_pos h.2).mul_right

theorem IsContinuousCompactSupport.halfMass_le (h : IsContinuousCompactSupport a) {r} (l : ∀ z, ‖p z‖ ≤ r) : halfMass (lift p a) ≤ l1 a * r := by
  have i := integrable_comp_pos (Z := Z) (h.nice.2.norm.mul_const r)
  rw [l1, ← integral_mul_const, ← integral_comp_pos (Z := Z)]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) i (.of_forall fun z => ?_)
  change half z * |_| ≤ _
  rw [lift, abs_mul, abs_of_pos (inv_pos.2 (half_pos' z)), mul_inv_cancel_left₀ (half_ne z)]
  exact (Complex.abs_re_le_norm _).trans (norm_mul_le_of_le le_rfl (l z))

variable (h : χ ∈ Irr Z)

def mode (t : ℝ) : Mode Z := ⟨χ, -(2 * .pi) * t, h⟩

theorem mode_e (t z) : (mode h t).e z = ch (t * Z.pos z) * idem χ z := by
  simp [Mode.e, Mode.char, mode, idem, ch, Real.fourierChar_apply]; ring_nf

include h

theorem continuous_idem : Continuous (idem χ) := continuous_const.mul ((Irr.continuous h).comp continuous_inv)

theorem Central.integral_char (k : Central p) (c : Continuous p) (y) : ∫ g, p g * χ (g * y) ∂haar Z = (∫ g, p g * χ g ∂haar Z) / χ 1 * χ y := by
  obtain ⟨σ, i : σ.Irreducible, rfl⟩ := h
  let M := matrixIntegral₂ (haar Z) fun g => p g • σ.hom g
  have e (y) : ∫ g, p g * σ.char (g * y) ∂haar Z = (M * σ.hom y).trace := by
    rw [matrixIntegral_mul (integrable_entries (by fun_prop)), trace_matrixIntegral (integrable_entries (by fun_prop))]; simp [URep.char]
  have s := i.eq_smul_one (M := M) fun z => by
    rw [commute_iff_eq, ← σ.hom_toKer z, matrixIntegral_mul (integrable_entries (by fun_prop)), mul_matrixIntegral (integrable_entries (by fun_prop))]
    generalize toKer Z z = g
    ext u v
    rw [matrixIntegral_apply, ← integral_mul_right_eq_self _ g⁻¹, ← integral_mul_left_eq_self _ g, matrixIntegral_apply]
    simp only [smul_mul_assoc, mul_smul_comm, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, k _ (g : Z)⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  have o := e 1
  simp only [mul_one, map_one] at o
  rw [e, o]; nth_rw 1 [s]; simp [URep.char]

theorem lift_lineConvolution (x : IsContinuousCompactSupport a) (y : IsContinuousCompactSupport b) :
    lift (idem χ) (lineConvolution a b) = conv (lift (idem χ) b) (lift (idem χ) a) + -conv (lift (idem χ) (I • b)) (lift (idem χ) (I • a)) := by
  ext z
  have c := continuous_idem h; have := y.1
  have e : lineConvolution a b (Z.pos z) * idem χ z = ∫ u, a (Z.pos u) * (b (Z.pos z - Z.pos u) * (idem χ u * idem χ (z * u⁻¹))) := by
    simp only [← mul_assoc (a _) (b _)]
    rw [integral_pos_mul (fun ξ => a ξ * b (Z.pos z - ξ)) fun t u => by
      simp [idem, mul_assoc, ← Z.real_neg, ← Z.real_comm, Irr.real_mul h]]
    have o := Irr.orthonormal h h
    simp only [← Irr.inv h, mul_comm (χ _) (χ _⁻¹)] at o
    simp only [idem, mul_assoc, mul_left_comm (χ _⁻¹) (χ 1), integral_const_mul, mul_inv_rev, inv_inv]
    rw [Central.integral_char h (p := fun z => χ z⁻¹) (fun x y => by simp [Irr.comm h x⁻¹]) ((Irr.continuous h).comp continuous_inv), o, lineConvolution, ite_true]
    field_simp
  rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, conv, conv, ← integral_sub ((y.isBdd c).integrable_conv (x.isBdd c) z)
    (((y.smul I).isBdd c).integrable_conv ((x.smul I).isBdd c) z), lift, e, ← RCLike.re_to_complex, ← integral_re (x.integrable_mul (by fun_prop)), ← integral_const_mul]
  congr 1; ext u; have := half_pos' u
  simp [lift, sub_eq_add_neg]; field_simp; ring

theorem conv_lift (c : Continuous β) (k : HasCompactSupport β) (n : Central β) :
    ∃ b : ℝ → ℂ, IsContinuousCompactSupport b ∧ (∀ t, 𝓕 b t = (mode h t).val β) ∧ ∀ a, Continuous a → conv β (lift (idem χ) a) = lift (idem χ) (lineConvolution b a) := by
  have := Irr.continuous h; have := continuous_idem h
  have i {f : Z → ℂ} (d : Continuous f) : Integrable fun z => (half z * β z : ℝ) * f z := ((IsBdd.of_continuous c k).continuous_mul continuous_half).integrable_smul d
  refine ⟨fun ξ => (∫ g : Z.ker, (half (Z.real ξ * g : Z) * β (Z.real ξ * g) : ℝ) * χ g ∂haar Z) / χ 1,
    ⟨(continuous_mean (by fun_prop)).div_const _, .intro (k.image Z.continuous_pos) fun ξ m => ?_⟩, fun t => ?_, fun a d => funext fun z => ?_⟩
  · have (g : Z.ker) : β (Z.real ξ * g) = 0 := image_eq_zero_of_notMem_tsupport fun k => m ⟨_, k, by simp⟩
    simp [this]
  · rw [fourier_eq_integral_mul_ch, Mode.val, Mode.tr_eq, integral_split (i (by fun_prop))]
    simp only [← integral_div, ← integral_mul_const]
    congr 1; ext ξ; congr 1; ext g
    simp [Mode.char, mode, ch, Real.fourierChar_apply, Irr.real_mul h]; ring_nf
  trans (half z)⁻¹ * (∫ y, (half y * β y : ℝ) * (a (Z.pos (y⁻¹ * z)) * idem χ (y⁻¹ * z))).re
  · rw [conv_apply', ← RCLike.re_to_complex, ← integral_re (i (by fun_prop)), ← integral_const_mul]
    congr 1; ext y; simp [lift]; ring
  rw [integral_split (i (by fun_prop)), lift, lineConvolution, ← integral_mul_const]
  congr 3; ext ξ
  have := Central.integral_char h (p := fun g => (half (Z.real ξ * g : Z) * β (Z.real ξ * g) : ℝ)) (fun x y => by
    have : β (Z.real ξ * (x * y)) = β (Z.real ξ * (y * x)) := by rw [← mul_assoc, Z.real_comm, mul_assoc, n, mul_assoc]
    simp only [this, half_mul, mul_comm (half x)]) (by fun_prop) z⁻¹
  trans (∫ g : Z.ker, (half (Z.real ξ * g : Z) * β (Z.real ξ * g) : ℝ) * χ (g * z⁻¹) ∂haar Z) * (a (Z.pos z - ξ) * χ 1)
  · rw [← integral_mul_const]; congr 1; ext g
    rw [idem, mul_inv_rev _ z, inv_inv, Irr.comm h z⁻¹, mul_assoc (Z.real ξ), Irr.real_mul h]; simp [neg_add_eq_sub]; ring
  · rw [this, idem]; ring

omit h in
theorem lift_flat (w : ℝ → ℝ) (a : ℝ → ℂ) : lift p (fun x => w x * a x) = weightedProfile w fun z => (a (Z.pos z) * p z).re := by
  ext; simp only [lift, weightedProfile, mul_assoc, Complex.re_ofReal_mul]; ring

theorem exists_trigCoefficients_of_mem_sines (m : a ∈ sines) : ∃ c, HasTrigCoefficients c fun z => (a (Z.pos z) * idem χ z).re := by
  induction m using Submodule.closure_induction with
  | zero => exact ⟨0, by simp [HasTrigCoefficients]⟩
  | add a b _ _ x y => exact ⟨_, by simpa only [Pi.add_def, add_mul, Complex.add_re] using x.choose_spec.add y.choose_spec⟩
  | smul_mem r a m => obtain ⟨t, rfl⟩ := m; exact ⟨_, by simpa only [mode_e, Pi.smul_apply, smul_eq_mul, mul_assoc] using HasTrigCoefficients.re (mode h t) r⟩

end GaussianFoundations.Zeros.Formula
