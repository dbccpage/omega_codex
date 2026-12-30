import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity

noncomputable section

open Real Set Filter Topology MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

open Cover

variable {Λ : DepthSpace} {W : Bundle Λ} {K : Type}

structure IsRegularLoss (C : ℝ) (loss : (K → RealFiltration W.Sub) → ℝ) : Prop where
  nonneg : 0 ≤ C
  zero : loss 0 = 0
  translate : ∀ {y : K → RealFiltration W.Sub} {R : ℝ}, (∀ κ, (y κ).IsBounded R) → ∀ c : ℝ,
    loss (fun κ => (y κ).translate c) = loss y
  le_add : ∀ {y y' : K → RealFiltration W.Sub} {R e : ℝ}, 0 ≤ R → 0 ≤ e → (∀ κ, (y κ).IsBounded R) →
    (∀ κ, (y' κ).IsBounded R) → (∀ κ, dist (y κ) (y' κ) ≤ e) → loss y ≤ loss y' + C * R * e

def lossOver (loss : (K → RealFiltration W.Sub) → ℝ) (u r : ℝ) (y : K → RealFiltration W.Sub) : ℝ :=
  ∫ v in u..u + r, loss ((exp v).toNNReal • y) / exp v

theorem NoLoss.exp_sub_le {u v r : ℝ} (hv : v ∈ Icc u (u + r)) (hr : r ≤ 1 / 2) :
    exp v - exp u ≤ 2 * r * exp u := by
  have h : |v - u| ≤ r := by rw [abs_of_nonneg] <;> linarith [hv.1, hv.2]
  have := (le_abs_self _).trans (abs_exp_sub_one_le (x := v - u) (by linarith))
  have e : exp v = exp (v - u) * exp u := by rw [← exp_add, sub_add_cancel]
  rw [e]; nlinarith [exp_pos u]

namespace IsRegularLoss

variable {C R : ℝ} {loss : (K → RealFiltration W.Sub) → ℝ} (h : IsRegularLoss C loss)
  {y : K → RealFiltration W.Sub}
include h

theorem mono {C' : ℝ} (le : C ≤ C') : IsRegularLoss C' loss :=
  ⟨h.nonneg.trans le, h.zero, h.translate, fun hR he b b' near => (h.le_add hR he b b' near).trans (by gcongr)⟩

theorem smul_translate (b : ∀ κ, (y κ).IsBounded R) (a : ℝ≥0) (c : ℝ) :
    loss (a • fun κ => (y κ).translate c) = loss (a • y) := by
  rw [← h.translate (y := a • y) (fun κ => (b κ).smul a) (a * c)]
  exact congrArg loss (funext fun κ => RealFiltration.smul_translate ..)

theorem lossOver_translate (b : ∀ κ, (y κ).IsBounded R) (u r c : ℝ) :
    lossOver loss u r (fun κ => (y κ).translate c) = lossOver loss u r y := by
  simp only [lossOver, h.smul_translate b]

theorem lossOver_const (u r c : ℝ) : lossOver loss u r (fun _ => const c) = 0 := by
  refine (h.lossOver_translate (y := 0) (R := 0) (fun _ => isInterleaved_self _ le_rfl) u r c).trans ?_
  have e (a : ℝ≥0) : a • (0 : K → RealFiltration W.Sub) = 0 := funext fun _ => RealFiltration.smul_zero a
  simp only [lossOver, e, h.zero, zero_div, intervalIntegral.integral_zero]

variable (dim : W.dim = 1) (hR : 0 ≤ R) (b : ∀ κ, (y κ).IsBounded R)
include dim hR b

theorem smul_le {a a' m : ℝ} (pos : 0 < a) (pos' : 0 < a') (le : a ≤ m) (le' : a' ≤ m) :
    loss (a.toNNReal • y) ≤ loss (a'.toNNReal • y) + C * (m * R) * (|a - a'| * R) := by
  have hm := pos.trans_le le
  refine h.le_add (by positivity) (by positivity) (fun κ => ((b κ).smul _).mono ?_)
    (fun κ => ((b κ).smul _).mono ?_) fun κ => ?_
  · rw [coe_toNNReal _ pos.le]; gcongr
  · rw [coe_toNNReal _ pos'.le]; gcongr
  · have e : a.toNNReal = (a / a').toNNReal * a'.toNNReal := by
      rw [← toNNReal_mul (by positivity), div_mul_cancel₀ _ pos'.ne']
    rw [Pi.smul_apply, Pi.smul_apply, e, RealFiltration.mul_smul, Fibres.dist_smul_self]
    have n := Fibres.norm_le_of_isBounded dim ((b κ).smul a'.toNNReal) (by positivity)
    rw [coe_toNNReal _ pos'.le] at n
    refine (mul_le_mul_of_nonneg_left n (abs_nonneg _)).trans_eq ?_
    rw [coe_toNNReal _ (by positivity), div_sub_one pos'.ne', abs_div, abs_of_pos pos']
    field_simp

theorem continuous : Continuous fun v => loss ((exp v).toNNReal • y) / exp v := by
  refine .div ?_ continuous_exp exp_ne_zero
  refine continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 ?_
  have c : Continuous fun v => C * (max (exp v) (exp u) * R) * (|exp v - exp u| * R) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun v => ?_) (c.tendsto' u 0 (by simp))
  have h1 := h.smul_le dim hR b (exp_pos v) (exp_pos u) (le_max_left _ _) (le_max_right _ _)
  have h2 := h.smul_le dim hR b (exp_pos u) (exp_pos v) (le_max_right _ _) (le_max_left _ _)
  rw [abs_sub_comm] at h2
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith

theorem le_of_lossOver_le {u r e : ℝ} (pos : 0 < r) (hr : r ≤ 1 / 2) (he : 0 ≤ e)
    (le : lossOver loss u r y ≤ r * (e * exp u)) :
    loss ((exp u).toNNReal • y) ≤ (2 * e + 4 * C * R ^ 2 * r) * exp u ^ 2 := by
  have c := h.continuous dim hR b
  obtain ⟨v, hv, min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : u ≤ u + r)) c.continuousOn
  have low := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : u ≤ u + r)
    intervalIntegrable_const (c.intervalIntegrable _ _) fun w hw => isMinOn_iff.1 min w hw
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at low
  have h1 := (div_le_iff₀ (exp_pos v)).1 (le_of_mul_le_mul_left (low.trans le) pos)
  have near := NoLoss.exp_sub_le hv hr
  have hu := exp_pos u
  have two : exp v ≤ 2 * exp u := by nlinarith
  have h2 := h.smul_le dim hR b hu (exp_pos v) (by linarith) two
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 hv.1))] at h2
  have := h.nonneg
  calc _ ≤ e * exp u * exp v + C * (2 * exp u * R) * ((exp v - exp u) * R) := by linarith
    _ ≤ e * exp u * (2 * exp u) + C * (2 * exp u * R) * (2 * r * exp u * R) := by gcongr
    _ = _ := by ring

end IsRegularLoss

end FontaineMazurTheory.DeRham
