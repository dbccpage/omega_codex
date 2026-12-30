import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.WienerLemma

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set

structure IsFlat (L : ℕ) (r : ℝ) (w : ℝ → ℝ) : Prop where
  continuous : Continuous w
  compact : HasCompactSupport w
  nonneg (x) : 0 ≤ w x
  integral : ∫ x, w x = r
  far {x : ℝ} : x < L → w x = 0
  slow {y : ℝ} : |y| ≤ L → L * ∫ x, |w (x - y) - w x| ≤ r

variable {L M : ℕ} {r s : ℝ} {w v : ℝ → ℝ}

theorem osc_ofReal_eq_integral_abs_sub (w : ℝ → ℝ) (y : ℝ) : osc (fun x => w x) y = ∫ x, |w (x - y) - w x| := by
  simp only [osc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

namespace IsFlat

theorem zero : IsFlat L 0 0 := ⟨continuous_const, .zero, by simp, by simp, by simp, by simp⟩

variable (h : IsFlat L r w)
include h

theorem integrable : Integrable w := h.continuous.integrable_of_hasCompactSupport h.compact
theorem integrable_abs_translate_sub (y : ℝ) : Integrable fun x => |w (x - y) - w x| := ((h.integrable.comp_sub_right y).sub h.integrable).abs
theorem mass_nonneg : 0 ≤ r := h.integral ▸ integral_nonneg h.nonneg

theorem integral_abs_translate_sub_le (y : ℝ) : ∫ x, |w (x - y) - w x| ≤ r + r := by
  refine (integral_mono (h.integrable_abs_translate_sub y) ((h.integrable.comp_sub_right y).add h.integrable) fun x => ?_).trans_eq ?_
  · exact (abs_sub _ _).trans_eq (by simp [abs_of_nonneg (h.nonneg _)])
  · rw [integral_add' (h.integrable.comp_sub_right y) h.integrable, integral_sub_right_eq_self, h.integral]

theorem mono (l : M ≤ L) : IsFlat M r w :=
  have l : (M : ℝ) ≤ L := mod_cast l
  ⟨h.1, h.2, h.3, h.4, fun k => h.far (k.trans_le l), fun k => le_trans (by gcongr) (h.slow (k.trans l))⟩

theorem smul (p : 0 ≤ s) : IsFlat L (s * r) (s • w) := by
  refine ⟨h.1.const_smul s, h.2.mul_left (f := fun _ => s), fun x => mul_nonneg p (h.3 x), by simp [integral_const_mul, h.4],
    fun k => by simp [h.far k], fun k => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg p, integral_const_mul]
  nlinarith [h.slow k]

theorem add (k : IsFlat L s v) : IsFlat L (r + s) (w + v) := by
  refine ⟨h.1.add k.1, h.2.add k.2, fun x => add_nonneg (h.3 x) (k.3 x), by rw [integral_add' h.integrable k.integrable, h.4, k.4],
    fun l => by simp [h.far l, k.far l], fun {y} l => le_trans ?_ (add_le_add (h.slow l) (k.slow l))⟩
  rw [← mul_add, ← integral_add (h.integrable_abs_translate_sub y) (k.integrable_abs_translate_sub y)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((h.integrable_abs_translate_sub y).add (k.integrable_abs_translate_sub y)) (.of_forall fun x => ?_)) L.cast_nonneg
  simpa only [Pi.add_apply, add_sub_add_comm] using abs_add_le _ _

theorem eq_zero (e : r = 0) : w = 0 := funext fun _ => by_contra fun n =>
  (h.1.integral_pos_of_hasCompactSupport_nonneg_nonzero h.2 h.3 n).ne' (h.4.trans e)

end IsFlat

theorem exists_isFlat (L : ℕ) : ∃ w, IsFlat L 1 w := by
  let b : ContDiffBump (3 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have t := (((continuous_osc_of_integrable (b.integrable_normed (μ := volume)).ofReal).tendsto 0).const_mul (L : ℝ)).eventually_lt_const
    (u := 1) (by simp [osc])
  obtain ⟨δ, p, t⟩ := Metric.eventually_nhds_iff.1 t
  obtain ⟨c, q, l⟩ := exists_pos_mul_lt (lt_min p one_pos) (L : ℝ)
  rw [lt_min_iff] at l
  have := b.continuous_normed (μ := volume)
  refine ⟨fun x => c * b.normed volume (c * x), by fun_prop, (b.hasCompactSupport_normed.comp_homeomorph (.mulLeft₀ c q.ne')).mul_left,
    fun x => mul_nonneg q.le (b.nonneg_normed _), (integral_scale _ q).trans b.integral_normed, fun {x} h => ?_, fun {y} h => ?_⟩
  · rw [b.normed_def, b.zero_of_le_dist (show 2 ≤ |c * x - 3| from le_abs.2 (.inr (by nlinarith)))]; simp
  refine le_of_eq_of_le ?_ (@t (c * y) (by simp [abs_of_pos q]; nlinarith)).le
  erw [osc_ofReal_eq_integral_abs_sub, ← integral_scale (fun x => |b.normed volume (x - c * y) - b.normed volume x|) q]
  simp [← mul_sub, abs_of_pos q]

def flat : Filter (ℝ → ℝ) := ⨅ L, 𝓟 {w | IsFlat L 1 w}

theorem flat_basis : flat.HasBasis (fun _ => True) fun L => {w | IsFlat L 1 w} :=
  hasBasis_iInf_principal (Antitone.directed_ge fun _ _ l _ h => IsFlat.mono h l)

instance : flat.NeBot := flat_basis.neBot_iff.2 fun _ => exists_isFlat _
instance : flat.IsCountablyGenerated := flat_basis.isCountablyGenerated

theorem eventually_flat (L : ℕ) : ∀ᶠ w in flat, IsFlat L 1 w := flat_basis.mem_of_mem trivial

theorem tendsto_flat (y : ℝ) : Tendsto (fun w : ℝ → ℝ => ∫ x, |w (x - y) - w x|) flat (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h => .of_forall fun w => h.trans_le (by positivity), fun ε p => ?_⟩
  obtain ⟨L, l⟩ := exists_nat_gt (max |y| (1 / ε))
  rw [max_lt_iff, div_lt_iff₀ p] at l
  exact (eventually_flat L).mono fun w h => lt_of_mul_lt_mul_left ((h.slow l.1.le).trans_lt l.2) L.cast_nonneg

def far : Ultrafilter (ℝ → ℝ) := .of flat

theorem far_le : far ≤ flat := Ultrafilter.of_le _

def steps (s : ℝ) : ℕ → Filter (ℝ → ℝ)
  | 0 => pure 0
  | k + 1 => (steps s k).bind fun w => map (w + s • ·) far

def long : Filter (ℝ → ℝ) := atTop.bind fun k : ℕ => steps (k : ℝ)⁻¹ k

theorem eventually_steps {P : (ℝ → ℝ) → Prop} {k} : (∀ᶠ w in steps s (k + 1), P w) ↔ ∀ᶠ w in steps s k, ∀ᶠ v in far, P (w + s • v) := .rfl

instance (k) : (steps s k).NeBot := by
  induction k with
  | zero => exact pure_neBot
  | succ k _ => exact ⟨fun h => by simpa using eventually_steps.1 (eventually_false_iff_eq_bot.2 h) |>.exists.choose_spec.exists⟩

instance : long.NeBot := ⟨fun h => by simpa using eventually_bind.1 (eventually_false_iff_eq_bot.2 h) |>.exists.choose_spec.exists⟩

theorem steps_flat (p : 0 ≤ s) (L k : ℕ) : ∀ᶠ w in steps s k, IsFlat L (k * s) w := by
  induction k with
  | zero => simpa [steps] using IsFlat.zero
  | succ k h =>
    refine eventually_steps.2 (h.mono fun w h => ((eventually_flat L).filter_mono far_le).mono fun v k => ?_)
    simpa [add_mul] using h.add (k.smul p)

theorem long_le : long ≤ flat := flat_basis.ge_iff.2 fun L _ => eventually_bind.2 <| (eventually_ne_atTop 0).mono fun k n => by
  simpa [n] using steps_flat (inv_nonneg.2 k.cast_nonneg) L k

theorem eventually_long {G : (ℝ → ℝ) → ℝ} {a b C ε : ℝ} (p : 0 < ε)
    (h : ∀ δ > 0, ∃ L, ∀ r w, IsFlat L r w → r ≤ 1 → ∀ s > 0, ∀ᶠ v in far, G (w + s • v) ≤ G w + s * (a + r * b + δ) + s ^ 2 * C) :
    ∀ᶠ w in long, G w ≤ G 0 + a + b / 2 + ε := by
  obtain ⟨L, h⟩ := h _ (half_pos p)
  have main {s : ℝ} (q : 0 < s) (k : ℕ) (l : k * s ≤ 1) :
      ∀ᶠ w in steps s k, G w ≤ G 0 + k * s * (a + ε / 2 + k * s * b / 2 + s * (C - b / 2)) := by
    induction k with
    | zero => simp [steps]
    | succ k ih =>
      push_cast at l ⊢
      refine eventually_steps.2 ?_
      filter_upwards [ih (by linarith), steps_flat q.le L k] with w g f
      exact (h _ w f (by linarith) s q).mono fun v _ => by linarith
  refine eventually_bind.2 ?_
  filter_upwards [eventually_gt_atTop 0, ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C - b / 2)).eventually_lt_const
    (u := ε / 2) (by simpa)] with k q l
  have e : (k : ℝ) * (k : ℝ)⁻¹ = 1 := by field_simp
  exact (main (by positivity) k e.le).mono fun w g => by rw [e] at g; linarith

end GaussianFoundations.Zeros.Formula
