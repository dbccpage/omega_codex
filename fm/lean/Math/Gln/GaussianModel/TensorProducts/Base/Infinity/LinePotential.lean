import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace GaussianTensorProducts.Base.Infinity
open Real MeasureTheory Set

structure Nice (F : ℝ → ℝ) (M : ℝ) : Prop where
  deriv (x) : ∃ d, HasDerivAt F d x ∧ |d| * (1 + |x|) ^ 3 ≤ M
  le (x) : |F x| * (1 + |x|) ^ 7 ≤ M

def bell (x : ℝ) : ℝ := exp (-π * x ^ 2)

variable {F B : ℝ → ℝ} {M N s u h g η r : ℝ}

theorem bell_pos (x) : 0 < bell x := exp_pos _

theorem bell_le (x) : bell x ≤ 1 := exp_le_one_iff.2 (by nlinarith [pi_pos, sq_nonneg x])

theorem le_bell (x) : 1 - bell x ≤ π * x ^ 2 := by unfold bell; linarith [add_one_le_exp (-π * x ^ 2)]

@[fun_prop] theorem continuous_bell : Continuous bell := by unfold bell; fun_prop

theorem nice_bell : ∃ N, Nice bell N := by
  have le (x) : bell x * (1 + |x|) ^ 7 ≤ exp 5 := by
    grw [add_comm, add_one_le_exp, bell, ← exp_nat_mul, ← exp_add, exp_le_exp, ← sq_abs]
    · push_cast; nlinarith [pi_gt_three, sq_nonneg (|x| - 7 / 6), sq_nonneg |x|]
    · exact (bell_pos x).le
  refine ⟨2 * π * exp 5, fun x => ⟨_, ((hasDerivAt_pow 2 x).const_mul (-π)).exp, ?_⟩, fun x => ?_⟩
  · have b := bell_pos x
    calc _ = 2 * π * (bell x * (|x| * (1 + |x|) ^ 3)) := by simp [bell, abs_of_pos pi_pos]; ring
      _ ≤ 2 * π * (bell x * ((1 + |x|) ^ 4 * (1 + |x|) ^ 3)) := by gcongr; exact (le_self_pow₀ (by simp) (by simp)).trans' (by simp)
      _ ≤ _ := by grw [← pow_add, le]
  · grw [abs_of_pos (bell_pos x), le]; nlinarith [pi_gt_three, exp_pos 5]

namespace Nice
variable (a : Nice F M)
include a

theorem nonneg : 0 ≤ M := le_trans (by positivity) (a.le 0)

theorem le' (x) (k : ℕ) (h : k ≤ 7 := by simp) : |F x| * (1 + |x|) ^ k ≤ M := le_trans (by gcongr; simp) (a.le x)

theorem continuous : Continuous F := continuous_iff_continuousAt.2 fun x => (a.deriv x).choose_spec.1.continuousAt

theorem le_inv (x) : |F x| * (1 + |x|) ^ 4 ≤ M * (1 + x ^ 2)⁻¹ := by
  grw [le_mul_inv_iff₀ (by positivity), ← a.le' x (4 + 2), pow_add _ 4 2, ← mul_assoc]
  gcongr; nlinarith [abs_nonneg x, sq_abs x]

theorem integrable : Integrable F := (integrable_inv_one_add_sq.const_mul M).mono' a.continuous.aestronglyMeasurable <| .of_forall fun x =>
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by simp))).trans (a.le_inv x)

theorem shift (u w) : |F (u + w) - F u| ≤ M * (1 + |w|) ^ 3 / (1 + |u|) ^ 3 * |w| := by
  choose d h l using a.deriv
  simpa using (convex_closedBall u |w|).norm_image_sub_le_of_norm_hasDerivWithin_le (x := u) (y := u + w) (C := M * (1 + |w|) ^ 3 / (1 + |u|) ^ 3)
    (fun x _ => (h x).hasDerivWithinAt) (fun x (m : |x - u| ≤ |w|) => by
      grw [le_div_iff₀ (by positivity), ← l x, mul_assoc, ← mul_pow, norm_eq_abs]
      gcongr _ * ?_ ^ 3; nlinarith [abs_nonneg x, abs_nonneg w, abs_sub_abs_le_abs_sub u x, abs_sub_comm u x]) (show |u - u| ≤ |w| by simp) (show |u + w - u| ≤ |w| by simp)

theorem conv (b : Nice B N) (z : 0 < s) (o : s ≤ 1) (u) : |(∫ v, F (u + s * v) * B v) - F u * ∫ v, B v| * (1 + |u|) ^ 3 ≤ π * M * N * s := by
  have m := a.nonneg
  have c := a.continuous
  have i : Integrable fun v => F (u + s * v) * B v := b.integrable.bdd_mul (c := M) (by fun_prop) (.of_forall fun _ => by simpa using a.le' _ 0)
  rw [← integral_const_mul, ← integral_sub i (b.integrable.const_mul _), ← le_div_iff₀ (by positivity)]
  refine (norm_integral_le_of_norm_le (G := ℝ) ((integrable_inv_one_add_sq.const_mul N).const_mul (M * s / (1 + |u|) ^ 3)) (.of_forall fun v => ?_)).trans_eq ?_
  · grw [← sub_mul, norm_eq_abs, abs_mul, a.shift, ← b.le_inv, abs_mul, abs_of_pos z]
    calc _ ≤ M * (1 + 1 * |v|) ^ 3 / (1 + |u|) ^ 3 * (s * (1 + |v|)) * |B v| := by gcongr; simp
      _ = _ := by ring
  · simp only [integral_const_mul, integral_univ_inv_one_add_sq]; ring

end Nice

def blur (F : ℝ → ℝ) (s u : ℝ) : ℝ := ∫ v, F (u + s * v) * bell v

theorem blur_near (a : Nice F M) (b : Nice bell N) (f0 : F 0 = 0) (i0 : ∫ x, F x = 0) (z : 0 < s) (u) :
    |blur F s u - F u * (1 - bell (u / s))| * (1 + s + |u|) ^ 3 ≤ 8 * (π * N + N + π) * M * s := by
  have m := a.nonneg
  have n := b.nonneg
  obtain ⟨y, rfl⟩ : ∃ y, u = s * y := ⟨u / s, by field_simp⟩
  have B := bell_pos y
  have e : |s * y| = s * |y| := by rw [abs_mul, abs_of_pos z]
  rw [mul_div_cancel_left₀ _ z.ne']
  obtain o | o := le_total s 1
  · have x := a.conv b z o (s * y)
    rw [show ∫ v, bell v = 1 by simp only [bell, integral_gaussian]; simp, mul_one, ← blur] at x
    have w : |F (s * y)| ≤ M * (1 + |s * y|) ^ 3 * |s * y| := by simpa [f0] using a.shift 0 (s * y)
    have w : |F (s * y) * bell y| * (1 + |s * y|) ^ 3 ≤ M * s * N := by
      grw [abs_mul, w, ← b.le y, e]
      calc _ ≤ M * (1 + 1 * |y|) ^ 3 * (s * (1 + |y|)) * |bell y| * (1 + 1 * |y|) ^ 3 := by gcongr; simp
        _ = _ := by ring
    grw [mul_one_sub, ← sub_add, abs_add_le, show 1 + s + |s * y| ≤ 2 * (1 + |s * y|) by linarith [abs_nonneg (s * y)], mul_pow]
    nlinarith [show 0 ≤ π * M * s by positivity]
  have x := b.conv a (inv_pos.2 z) (inv_le_one_of_one_le₀ o) (-y)
  have : ∫ v, bell (-y + s⁻¹ * v) * F v = s * blur F s (s * y) := by
    rw [← integral_add_left_eq_self _ (s * y), blur]
    have := Measure.integral_comp_inv_mul_left (fun v => F (s * y + s * v) * bell v) s
    rw [abs_of_pos z, smul_eq_mul] at this
    rw [← this]; congr with v; rw [mul_comm]; congr 2 <;> field_simp; ring
  rw [i0, mul_zero, sub_zero, this, abs_neg, abs_mul, abs_of_pos z, le_mul_inv_iff₀ z] at x
  have w : |F (s * y) * (1 - bell y)| * (1 + |y|) ^ 3 * s ^ 2 ≤ π * M := by
    grw [abs_mul, abs_of_nonneg (sub_nonneg.2 (bell_le y)), le_bell, ← a.le' (s * y) 5, e, ← sq_abs y]
    calc _ = π * |F (s * y)| * (s * |y|) ^ 2 * (1 + 1 * |y|) ^ 3 := by ring
      _ ≤ π * |F (s * y)| * (1 + s * |y|) ^ 2 * (1 + s * |y|) ^ 3 := by gcongr; simp
      _ = _ := by ring
  grw [abs_sub, show 1 + s + |s * y| ≤ 2 * s * (1 + |y|) by nlinarith [abs_nonneg y], mul_pow]
  nlinarith [show 0 ≤ N * M * s by positivity, mul_le_mul_of_nonneg_left x z.le, mul_le_mul_of_nonneg_left w z.le]

def atom (F : ℝ → ℝ) (u h a : ℝ) : ℝ := bell (h / exp a) * blur F (exp a) u

def sharp (u h a : ℝ) : ℝ := bell (h / exp a) * (1 - bell (u / exp a))

theorem sharp_nonneg (u h a) : 0 ≤ sharp u h a := mul_nonneg (bell_pos _).le (sub_nonneg.2 (bell_le _))

theorem integrable_exp_neg_abs₂ : Integrable fun a : ℝ => exp (-|a|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  exact ((integrableOn_exp_Iic 0).congr_fun (fun x m => by simp [abs_of_nonpos (mem_Iic.1 m)]) measurableSet_Iic).union
    ((integrableOn_exp_neg_Ioi 0).congr_fun (fun x m => by simp [abs_of_pos (mem_Ioi.1 m)]) measurableSet_Ioi)

theorem integrable_sharp (u) (z : 0 < h) : Integrable (sharp u h) := by
  obtain ⟨N, b⟩ := nice_bell
  refine ((integrable_exp_neg_abs₂.comp_sub_left (log h)).const_mul (π * (u / h) ^ 2 * N)).mono' (by unfold sharp; fun_prop (disch := intros; positivity)) (.of_forall fun a => ?_)
  have e : h / exp a = exp (log h - a) := by rw [exp_sub, exp_log z]
  rw [norm_of_nonneg (sharp_nonneg ..), sharp, show u / exp a = u / h * (h / exp a) by field_simp, e]
  generalize log h - a = x
  have B := bell_pos (exp x)
  have k := b.le' (exp x) 3
  rw [abs_exp, abs_of_pos B] at k
  have : exp x ^ 2 ≤ (1 + exp x) ^ 3 * exp (-|x|) := by
    have p := exp_pos x
    obtain e | e := abs_choice x <;> rw [e]
    · rw [exp_neg, le_mul_inv_iff₀ p, ← pow_succ]; gcongr; simp
    · rw [neg_neg]; nlinarith [pow_pos p 3, pow_pos p 4]
  grw [le_bell, ← k, mul_pow, this]; linarith

theorem exists_atom : ∃ C ≥ 0, ∀ F M u h, Nice F M → F 0 = 0 → ∫ x, F x = 0 →
    Integrable (fun a => atom F u h a - F u * sharp u h a) ∧ ∫ a, ‖atom F u h a - F u * sharp u h a‖ ≤ C * M / (1 + (|u| + |h|)) ^ 2 := by
  obtain ⟨N, b⟩ := nice_bell
  have n := b.nonneg
  refine ⟨N * (8 * (π * N + N + π)) * ∫ a : ℝ, exp (-|a|), by positivity, fun F M u h f f0 i0 => ?_⟩
  have m := f.nonneg
  have c := f.continuous
  set B := 1 + (|u| + |h|) with eB
  have pos : 0 < B := by positivity
  have le (a) : ‖atom F u h a - F u * sharp u h a‖ ≤ N * (8 * (π * N + N + π)) * M / B ^ 2 * exp (-|a - log B|) := by
    have z := exp_pos a
    have x : ‖atom F u h a - F u * sharp u h a‖ * (B + exp a) ^ 3 ≤ N * (8 * (π * N + N + π) * M * exp a) := by
      refine le_trans ?_ (mul_le_mul (b.le' (h / exp a) 3) (blur_near f b f0 i0 z u) (by positivity) n)
      rw [atom, sharp, mul_left_comm (F u), ← mul_sub, norm_eq_abs, abs_mul, mul_mul_mul_comm, ← mul_pow]
      gcongr _ * ?_ ^ 3
      have : |h / exp a| * exp a = |h| := by rw [abs_div, abs_exp]; field_simp
      nlinarith [abs_nonneg (h / exp a), abs_nonneg u]
    have y : exp a ≤ exp (-|a - log B|) / B ^ 2 * (B + exp a) ^ 3 := by
      obtain e | e := abs_choice (a - log B) <;> simp only [e, neg_sub, exp_sub, exp_log pos] <;> field_simp
      · rw [pow_succ _ 2]; gcongr <;> linarith
      · gcongr; linarith
    refine le_of_mul_le_mul_right (x.trans ?_) (by positivity)
    conv_lhs => rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left y (by positivity)).trans_eq (by ring)
  have i := (integrable_exp_neg_abs₂.comp_sub_right (log B)).const_mul (N * (8 * (π * N + N + π)) * M / B ^ 2)
  have : Measurable fun a => blur F (exp a) u := (StronglyMeasurable.integral_prod_right (Continuous.stronglyMeasurable (by fun_prop))).measurable
  have j := i.mono' (f := fun a => atom F u h a - F u * sharp u h a) (Measurable.aestronglyMeasurable (by unfold atom sharp; fun_prop)) (.of_forall le)
  refine ⟨j, (integral_mono j.norm i le).trans_eq ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self fun a => exp (-|a|)]; ring

theorem exists_sum (z : 0 < r) : ∃ S ≤ 1 + 2 / r, HasSum (fun k : ℤ => ((1 + r * |(k : ℝ)|) ^ 2)⁻¹) S := by
  have le (n) : ∑ k ∈ Finset.range n, ((1 + r * (k + 1)) ^ 2)⁻¹ ≤ r⁻¹ := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans ((Finset.sum_range_sub' (fun k => (r * (1 + r * k))⁻¹) n).trans_le (by simp; positivity))
    push_cast; field_simp; nlinarith
  have s := summable_of_sum_range_le (fun _ => by positivity) le
  have t := s.tsum_le_of_sum_range_le le
  refine ⟨_, ?_, .of_add_one_of_neg_add_one (s.hasSum.congr_fun fun k => ?_) (s.hasSum.congr_fun fun k => ?_)⟩
  · simp [div_eq_mul_inv]; linarith
  all_goals push_cast; simp only [abs_neg, abs_of_pos (Nat.cast_add_one_pos (α := ℝ) k)]

theorem exists_lattice : ∃ C ≥ 0, ∀ F M g η, Nice F M → F 0 = 0 → ∫ x, F x = 0 → 0 < η → Summable (fun k : ℤ => F (g * k)) →
    |(∫ a, ∑' k : ℤ, atom F (g * k) (η * k) a) - (∑' k : ℤ, F (g * k)) * ∫ a, sharp g η a| ≤ C * M * (1 + 2 / (|g| + η)) := by
  obtain ⟨C, c, h⟩ := exists_atom
  refine ⟨C, c, fun F M g η f f0 i0 z sum => ?_⟩
  have m := f.nonneg
  obtain ⟨S, l, s⟩ := exists_sum (r := |g| + η) (by positivity)
  have e (k : ℤ) (a) : F (g * k) * sharp (g * k) (η * k) a = F (g * k) * sharp g η (a - log k) := by
    obtain rfl | n := eq_or_ne k 0
    · simp [f0]
    simp only [sharp, bell, exp_sub, exp_log_eq_abs (Int.cast_ne_zero.2 n), div_pow, sq_abs, mul_pow, div_div_eq_mul_div]
  have i (k : ℤ) : Integrable fun a => F (g * k) * sharp (g * k) (η * k) a := by
    simp only [e]; exact ((integrable_sharp g z).comp_sub_right _).const_mul _
  choose j le using fun k : ℤ => h F M (g * k) (η * k) f f0 i0
  simp only [abs_mul, abs_of_pos z, ← add_mul, div_eq_mul_inv] at le
  have t (k : ℤ) : Integrable (atom F (g * k) (η * k)) := ((j k).add (i k)).congr (.of_forall fun _ => by simp)
  have := hasSum_integral_of_summable_integral_norm t <| ((s.summable.mul_left (C * M)).add (sum.norm.mul_right (∫ a, ‖sharp g η a‖))).of_nonneg_of_le
    (fun _ => by positivity) fun k => by
      grw [← le, integral_mono (t k).norm ((j k).norm.fun_add (i k).norm) fun _ => norm_le_norm_sub_add .., integral_add (j k).norm (i k).norm]
      simp only [e, norm_mul, integral_const_mul, integral_sub_right_eq_self fun a => ‖sharp g η a‖, le_rfl]
  grw [← l]
  refine (this.sub (sum.hasSum.mul_right _)).norm_le_of_bounded (s.mul_left _) fun k => le_trans ?_ ((norm_integral_le_integral_norm _).trans (le k))
  rw [integral_sub (t k) (i k)]; simp only [e, integral_const_mul, integral_sub_right_eq_self, le_rfl]

end GaussianTensorProducts.Base.Infinity
