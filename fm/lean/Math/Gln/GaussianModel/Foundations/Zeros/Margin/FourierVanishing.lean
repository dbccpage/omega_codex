import Mathlib

noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped Convolution ContDiff

variable {a b φ : ℝ → ℝ} {Γ : Set ℝ}

theorem integrable_decay {c : ℝ} (h : 0 < c) : Integrable fun x : ℝ => Real.exp (-c * |x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  exact ((integrableOn_exp_mul_Iic h 0).congr_fun (fun x (hx : x ≤ 0) => by simp [abs_of_nonpos hx])
    measurableSet_Iic).union ((exp_neg_integrableOn_Ioi 0 h).congr_fun (fun x (hx : 0 < x) => by
      simp [abs_of_pos hx]) measurableSet_Ioi)

theorem integrable_of_decay {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (C c : ℝ) (hc : 0 < c)
    (hm : AEStronglyMeasurable f) (h : ∀ x, ‖f x‖ ≤ C * Real.exp (-c * |x|)) : Integrable f :=
  ((integrable_decay hc).const_mul C).mono' hm (.of_forall h)

def ft (φ : ℝ → ℝ) (t : ℂ) : ℂ := ∫ x, φ x * Complex.exp (t * x * I)

theorem norm_term (r : ℝ) (t : ℂ) (x : ℝ) : ‖r * Complex.exp (t * x * I)‖ = |r| * Real.exp (-t.im * x) := by
  simp [Complex.norm_exp]

theorem integrable_term (h : Integrable φ) (t : ℝ) : Integrable fun x : ℝ => φ x * Complex.exp (t * x * I) :=
  h.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => by simp [Complex.norm_exp])

theorem fourierTransform_add (ha : Integrable a) (hb : Integrable b) (t : ℝ) : ft (fun x => a x + b x) t = ft a t + ft b t := by
  simp only [ft, Complex.ofReal_add, add_mul]; exact integral_add (integrable_term ha t) (integrable_term hb t)

theorem fourier_sub_real (ha : Integrable a) (hb : Integrable b) (t : ℝ) : ft (fun x => a x - b x) t = ft a t - ft b t := by
  simp only [ft, Complex.ofReal_sub, sub_mul]; exact integral_sub (integrable_term ha t) (integrable_term hb t)

theorem fourier_const_mul_real (c : ℝ) (a : ℝ → ℝ) (t : ℂ) : ft (fun x => c * a x) t = c * ft a t := by
  simp [ft, mul_assoc, integral_const_mul]

theorem fourierTransform_shift (a : ℝ → ℝ) (y : ℝ) (t : ℂ) : ft (fun x => a (x - y)) t = ft a t * Complex.exp (t * y * I) := by
  rw [ft, ← integral_add_right_eq_self _ y, ft, ← integral_mul_const]
  simp [mul_add, add_mul, Complex.exp_add, mul_assoc]

theorem fourier_neg_eq_conj (a : ℝ → ℝ) (t : ℝ) : ft a (-t) = conj (ft a t) := by
  simp [ft, ← integral_conj, ← Complex.exp_conj]

theorem fourier_comp_neg (a : ℝ → ℝ) (t : ℂ) : ft (fun x => a (-x)) t = ft a (-t) := by
  rw [ft, ← integral_neg_eq_self]; simp [ft]

theorem fourierTransform_zero (a : ℝ → ℝ) : ft a 0 = ↑(∫ x, a x) := by simp [ft, integral_complex_ofReal]

theorem norm_fourierTransform_le (a : ℝ → ℝ) (t : ℝ) : ‖ft a t‖ ≤ ∫ x, |a x| :=
  (norm_integral_le_integral_norm _).trans_eq (by simp [Complex.norm_exp])

theorem fourier_convolution_eq_mul (ha : Integrable a) (hb : Integrable b) (t : ℝ) : ft (a ⋆ b) t = ft a t * ft b t := by
  refine Eq.trans ?_ (integral_convolution (.mul ℝ ℂ) (integrable_term ha t) (integrable_term hb t))
  simp only [ft, convolution_def, ← integral_complex_ofReal, ← integral_mul_const]
  congr 1; ext x; congr 1; ext y
  simp [mul_sub, sub_mul, Complex.exp_sub]; field_simp

theorem differentiableAt_fourierTransform {t : ℂ} {ε : ℝ} (hε : 0 < ε) (hm : Measurable φ)
    (h : Integrable fun x => |φ x| * Real.exp (-t.im * x + 2 * ε * |x|)) : DifferentiableAt ℂ (ft φ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s (x : ℝ) => φ x * Complex.exp (s * x * I))
    (F' := fun s x => φ x * Complex.exp (s * x * I) * (x * I)) (Metric.ball_mem_nhds t hε)
    (.of_forall fun _ => by fun_prop) (h.mono' (by fun_prop) (.of_forall fun x => ?_)) (by fun_prop)
    (.of_forall fun x s hs => ?_) (h.div_const ε) (.of_forall fun x s _ => ?_)).2.differentiableAt
  · rw [norm_term]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : |t.im - s.im| ≤ ε := (Complex.abs_im_le_norm (t - s)).trans (mem_ball_iff_norm'.1 hs).le
    have h2 : (t.im - s.im) * x ≤ ε * |x| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have h3 : |x| ≤ Real.exp (ε * |x|) / ε := by rw [le_div_iff₀ hε]; linarith [Real.add_one_le_exp (ε * |x|)]
    rw [norm_mul, norm_term, show ‖x * I‖ = |x| by simp]
    calc _ ≤ |φ x| * Real.exp (-s.im * x) * (Real.exp (ε * |x|) / ε) := by gcongr
      _ = |φ x| * Real.exp (-s.im * x + ε * |x|) / ε := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr _ * Real.exp ?_ / _; linarith
  · simpa [mul_assoc] using ((((hasDerivAt_id s).mul_const (x : ℂ)).mul_const I).cexp).const_mul (φ x : ℂ)

structure Principal (Γ : Set ℝ) (a : ℝ → ℝ) : Prop where
  integrable : Integrable a
  zero {t : ℝ} : t ∈ Γ → ft a t = 0

namespace Principal

theorem add (ha : Principal Γ a) (hb : Principal Γ b) : Principal Γ fun x => a x + b x :=
  ⟨ha.1.add hb.1, fun h => by simp [fourierTransform_add ha.1 hb.1, ha.2 h, hb.2 h]⟩

theorem const_mul (ha : Principal Γ a) (c : ℝ) : Principal Γ fun x => c * a x :=
  ⟨ha.1.const_mul c, fun h => by simp [fourier_const_mul_real, ha.2 h]⟩

theorem shift (ha : Principal Γ a) (y : ℝ) : Principal Γ fun x => a (x - y) :=
  ⟨ha.1.comp_sub_right y, fun h => by simp [fourierTransform_shift, ha.2 h]⟩

theorem reflect (ha : Principal Γ a) : Principal Γ fun x => a (-x) :=
  ⟨ha.1.comp_neg, fun h => by simp [fourier_comp_neg, fourier_neg_eq_conj, ha.2 h]⟩

theorem convolution (ha : Principal Γ a) (hb : Integrable b) : Principal Γ (a ⋆ b) :=
  ⟨ha.1.integrable_convolution _ hb, fun h => by simp [fourier_convolution_eq_mul ha.1 hb, ha.2 h]⟩

end Principal

structure Weight (w : ℝ → ℝ) : Prop where
  integrable : Integrable w
  nonneg (x) : 0 ≤ w x
  le (x y) : w x ≤ Real.exp |x - y| * w y

namespace Weight
variable {w : ℝ → ℝ} (h : Weight w)
include h

theorem near {x y : ℝ} (hxy : |x - y| ≤ 1) : w x ≤ 3 * w y :=
  (h.le x y).trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hxy).trans Real.exp_one_lt_three.le) (h.nonneg y))

theorem shift (y : ℝ) : Weight fun x => w (x + y) :=
  ⟨h.1.comp_add_right y, fun _ => h.nonneg _, fun x x' => by simpa using h.le (x + y) (x' + y)⟩

theorem reflect : Weight fun x => w (-x) :=
  ⟨h.1.comp_neg, fun _ => h.nonneg _, fun x y => by simpa only [neg_sub_neg, abs_sub_comm] using h.le (-x) (-y)⟩

end Weight

def wt (δ C x : ℝ) : ℝ := min (min (δ * Real.exp (1 * x)) (δ * Real.exp (1 / 4 * x))) (C * Real.exp (-1 * x))

variable {δ C : ℝ}

@[fun_prop] theorem continuous_wt (δ C : ℝ) : Continuous (wt δ C) := by unfold wt; fun_prop

theorem wt_nonneg (hδ : 0 ≤ δ) (hC : 0 ≤ C) (x : ℝ) : 0 ≤ wt δ C x := by unfold wt; positivity

theorem wt_mul {c : ℝ} (hc : 0 ≤ c) (δ C x : ℝ) : wt (c * δ) (c * C) x = c * wt δ C x := by
  simp only [wt, mul_min_of_nonneg _ _ hc, mul_assoc]

theorem exp_mul_wt (s δ C x : ℝ) : Real.exp (s * x) * wt δ C x =
    min (min (δ * Real.exp ((s + 1) * x)) (δ * Real.exp ((s + 1 / 4) * x))) (C * Real.exp ((s + -1) * x)) := by
  simp only [wt, mul_min_of_nonneg _ _ (Real.exp_pos _).le, add_mul, Real.exp_add, mul_left_comm]

theorem integrable_wt (hδ : 0 ≤ δ) (hC : 0 ≤ C) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    Integrable fun x => Real.exp (s * x) * wt δ C x := by
  refine integrable_of_decay (δ + C) (1 / 2) (by norm_num) (by fun_prop) fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wt_nonneg hδ hC x)), exp_mul_wt]
  rw [abs_le] at hs
  rcases le_total x 0 with h | h
  · refine min_le_of_left_le (min_le_of_left_le ?_)
    rw [abs_of_nonpos h]; gcongr ?_ * Real.exp ?_ <;> nlinarith
  · refine min_le_of_right_le ?_
    rw [abs_of_nonneg h]; gcongr ?_ * Real.exp ?_ <;> nlinarith

theorem integral_wt_le (hδ : 0 ≤ δ) (hC : 0 ≤ C) :
    ∫ x, Real.exp (-(1 / 2) * x) * wt δ C x ≤ δ * ∫ x : ℝ, Real.exp (-(1 / 4) * |x|) := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_wt hδ hC (by norm_num)) ((integrable_decay (by norm_num)).const_mul δ) fun x => ?_
  simp only [exp_mul_wt]
  rcases le_total x 0 with h | h
  · refine min_le_of_left_le (min_le_of_left_le ?_)
    rw [abs_of_nonpos h]; gcongr _ * Real.exp ?_; linarith
  · refine min_le_of_left_le (min_le_of_right_le ?_)
    rw [abs_of_nonneg h]; gcongr _ * Real.exp ?_; linarith

theorem weight_wt (hδ : 0 ≤ δ) (hC : 0 ≤ C) : Weight (wt δ C) := by
  refine ⟨by simpa using integrable_wt hδ hC (s := 0) (by norm_num), wt_nonneg hδ hC, fun x y => ?_⟩
  simp only [wt, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_left_comm (Real.exp _), ← Real.exp_add]
  gcongr <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]

end GaussianFoundations.Zeros.Margins
