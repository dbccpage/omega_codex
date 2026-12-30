import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff Convolution Pointwise

namespace FontaineMazurTheory.Weil

variable {a b u C : ℝ} {k l D E : ℝ → ℝ}

def conv (k D : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v, k v * D (u - v)

theorem conv_eq_convolution (k D : ℝ → ℝ) : conv k D = k ⋆[ContinuousLinearMap.mul ℝ ℝ] D := rfl

theorem conv_comm (k D : ℝ → ℝ) : conv k D = conv D k := by
  ext u
  rw [conv, ← integral_sub_left_eq_self _ _ u]
  simp [conv, mul_comm]

theorem conv_nonneg (hk : 0 ≤ k) (hD : 0 ≤ D) : 0 ≤ conv k D := fun _ =>
  integral_nonneg fun _ => mul_nonneg (hk _) (hD _)

@[simp] theorem conv_zero_left (D : ℝ → ℝ) : conv 0 D = 0 := by ext; simp [conv]

theorem conv_smul_left (c : ℝ) (k D : ℝ → ℝ) : conv (c • k) D = c • conv k D := by
  ext; simp [conv, mul_assoc, integral_const_mul]

theorem conv_smul_right (c : ℝ) (k D : ℝ → ℝ) : conv k (c • D) = c • conv k D := by
  rw [conv_comm, conv_smul_left, conv_comm]

theorem conv_translate_right (a : ℝ) (k D : ℝ → ℝ) :
    conv k (translate a D) = translate a (conv k D) := by
  ext; simp [conv, sub_right_comm]

theorem conv_translate_left (a : ℝ) (k D : ℝ → ℝ) :
    conv (translate a k) D = translate a (conv k D) := by
  rw [conv_comm, conv_translate_right, conv_comm]

theorem reflect_conv (k D : ℝ → ℝ) : reflect (conv k D) = conv (reflect k) (reflect D) := by
  ext u
  rw [reflect, conv, ← integral_const_mul, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [reflect]
  rw [mul_mul_mul_comm, ← exp_add]
  ring_nf

theorem conv_eq_zero_of_ge (hk : ∀ v, a < v → k v = 0) (hD : ∀ v, b ≤ v → D v = 0)
    (hu : a + b ≤ u) : conv k D u = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun v => ?_)
  obtain lt | le := lt_or_ge a v
  exacts [mul_eq_zero_of_left (hk v lt) _, mul_eq_zero_of_right _ (hD _ (by linarith))]

theorem conv_eq_zero_of_le (hk : ∀ v < a, k v = 0) (hD : ∀ v ≤ b, D v = 0)
    (hu : u ≤ a + b) : conv k D u = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun v => ?_)
  obtain lt | le := lt_or_ge v a
  exacts [mul_eq_zero_of_left (hk v lt) _, mul_eq_zero_of_right _ (hD _ (by linarith))]

theorem transform_conv {s : ℂ} (hk : Integrable fun u : ℝ => k u * Complex.exp (s * u))
    (hD : Integrable fun u : ℝ => D u * Complex.exp (s * u)) :
    transform (conv k D) s = transform k s * transform D s := by
  refine .trans ?_ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hk hD)
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [conv, convolution_def, ← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  push_cast
  ring_nf

theorem hat_conv (hk : Regular k) (hD : Regular D) (t : ℝ) :
    hat (conv k D) t = hat k t * hat D t :=
  transform_conv (hk.integrable_mul_cexp (by norm_num)) (hD.integrable_mul_cexp (by norm_num))

theorem deg_conv (hk : Integrable k) (hD : Integrable D) : deg (conv k D) = deg k * deg D :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk hD

theorem wt_conv (hk : Regular k) (hD : Regular D) : wt (conv k D) = wt k * wt D := by
  simp only [← deg_reflect, reflect_conv, deg_conv hk.reflect.integrable hD.reflect.integrable]

theorem envelope_mul_envelope_le (u v : ℝ) : envelope u * envelope v ≤ envelope (u + v) := by
  simp only [envelope, ← exp_add, exp_le_exp]
  linarith [abs_add_le u v]

theorem abs_conv_le_envelope (hk : Integrable fun v => |k v| / envelope v)
    (hD : ∀ u, |D u| ≤ C * envelope u) (u : ℝ) :
    |conv k D u| ≤ (∫ v, |k v| / envelope v) * C * envelope u := by
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hD 0)) (envelope_pos 0)
  rw [mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (f := fun v => k v * D (u - v)) (hk.mul_const _)
    (.of_forall fun v => ?_)
  have le : envelope (u - v) ≤ envelope u / envelope v := by
    simpa [le_div_iff₀ (envelope_pos v)] using envelope_mul_envelope_le (u - v) v
  grw [Real.norm_eq_abs, abs_mul, hD, le]
  exact le_of_eq (by ring)

namespace IsTest

theorem integrable_conv (hk : IsTest k) (hD : LocallyIntegrable D) (u : ℝ) :
    Integrable fun v => k v * D (u - v) :=
  hk.2.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hk.continuous hD u

theorem conv_add_left (hk : IsTest k) (hl : IsTest l) (hD : LocallyIntegrable D) :
    conv (k + l) D = conv k D + conv l D := by
  ext u
  simp [conv, add_mul, integral_add (hk.integrable_conv hD u) (hl.integrable_conv hD u)]

theorem conv_sub_left (hk : IsTest k) (hl : IsTest l) (hD : LocallyIntegrable D) :
    conv (k - l) D = conv k D - conv l D := by
  ext u
  simp [conv, sub_mul, integral_sub (hk.integrable_conv hD u) (hl.integrable_conv hD u)]

theorem conv_add_right (hk : IsTest k) (hD : LocallyIntegrable D) (hE : LocallyIntegrable E) :
    conv k (D + E) = conv k D + conv k E := by
  ext u
  simp [conv, mul_add, integral_add (hk.integrable_conv hD u) (hk.integrable_conv hE u)]

theorem conv_sub_right (hk : IsTest k) (hD : LocallyIntegrable D) (hE : LocallyIntegrable E) :
    conv k (D - E) = conv k D - conv k E := by
  ext u
  simp [conv, mul_sub, integral_sub (hk.integrable_conv hD u) (hk.integrable_conv hE u)]

theorem hasDerivAt_conv (hk : IsTest k) (hD : LocallyIntegrable D) (u : ℝ) :
    HasDerivAt (conv k D) (conv (deriv k) D u) u :=
  hk.2.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (hk.1.of_le (by simp)) hD u

theorem deriv_conv (hk : IsTest k) (hD : LocallyIntegrable D) :
    deriv (conv k D) = conv (deriv k) D :=
  deriv_eq (hk.hasDerivAt_conv hD)

theorem iteratedDeriv_conv (hk : IsTest k) (hD : LocallyIntegrable D) (n : ℕ) :
    iteratedDeriv n (conv k D) = conv (iteratedDeriv n k) D := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, (hk.iteratedDeriv n).deriv_conv hD, iteratedDeriv_succ]

theorem contDiff_conv (hk : IsTest k) (hD : LocallyIntegrable D) : ContDiff ℝ ∞ (conv k D) :=
  hk.2.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hk.1 hD

theorem isTest_conv (hk : IsTest k) (hD : LocallyIntegrable D) (hs : HasCompactSupport D) :
    IsTest (conv k D) :=
  ⟨hk.contDiff_conv hD, hk.2.convolution (ContinuousLinearMap.mul ℝ ℝ) hs⟩

theorem integrable_div_envelope (hk : IsTest k) : Integrable fun v => |k v| / envelope v := by
  simpa [abs_mul, abs_of_pos (envelope_pos _), div_eq_mul_inv] using
    (hk.integrable_mul (continuous_envelope.inv₀ fun v => (envelope_pos v).ne')).abs

theorem isSmooth_conv_of_le (hk : IsTest k) (hD : LocallyIntegrable D)
    (h : ∀ u, |D u| ≤ C * envelope u) : IsSmooth (conv k D) :=
  ⟨hk.contDiff_conv hD, fun n => hk.iteratedDeriv_conv hD n ▸
    ⟨_, abs_conv_le_envelope (hk.iteratedDeriv n).integrable_div_envelope h⟩⟩

theorem isSmooth_conv (hk : IsTest k) (hD : Regular D) : IsSmooth (conv k D) :=
  have ⟨_, h⟩ := hD
  hk.isSmooth_conv_of_le hD.integrable.locallyIntegrable h.abs_le

end IsTest

end FontaineMazurTheory.Weil
