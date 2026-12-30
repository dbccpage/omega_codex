import Gln.GaussianModel.MaassForms.Adelic.CuspSpace
import Gln.GaussianModel.MaassForms.Adelic.CuspVolume

namespace Maass.Automorphic.Decay
open Adelic Filter Topology MeasureTheory Set
open scoped MatrixGroups ENNReal
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Set (G ℓ)} {φ : G ℓ → ℝ}

theorem value_mul (φ : G ℓ → ℝ) (v) (a g : G ℓ) : value φ v (a * g : G ℓ) = value (fun u => φ (a * u)) v g := by
  rw [value, ← integral_mul_left_eq_self _ a]; simp [value, mul_assoc]

theorem lintegral_le_alt (h : IsCompact K) : ∃ c : ℝ, ∀ (f : Edges ℓ → ℝ≥0∞) (g : G ℓ), Measurable f →
    ∫⁻ u in K, f (u⁻¹ • g) ≤ .ofReal (c * alt g) * ∫⁻ x, f x := by
  obtain ⟨c, b⟩ := card_le_alt h 0
  refine ⟨c, fun f g m => ?_⟩
  have k : Measurable fun u : G ℓ => K.indicator (fun u => f (u⁻¹ • g)) (g / u) :=
    ((m.comp (Continuous.measurable (by fun_prop))).indicator h.measurableSet).comp (by fun_prop)
  rw [← lintegral_indicator h.measurableSet, ← lintegral_div_left_eq_self _ g, ← lintegral_unfold (Γe ℓ) k.aemeasurable,
    ← lintegral_const_mul _ m]
  refine lintegral_mono fun x => ?_
  obtain ⟨a, b⟩ := b g x.out
  set s := {γ ∈ Γv ℓ 0 | g * γ * x.out⁻¹ ∈ K}
  calc _ ≤ ∑' γ : Γe ℓ, s.indicator (fun _ => f x) γ.1⁻¹ := ENNReal.tsum_le_tsum fun γ => indicator_apply_le' (fun k => by
          rw [indicator_of_mem (s := s) ⟨inv_mem (Γe_le false γ.2), by simpa [div_eq_mul_inv, mul_assoc] using k⟩]; simp) (by simp)
    _ ≤ ∑' γ, s.indicator (fun _ => f x) γ := ENNReal.tsum_comp_le_tsum_of_injective (inv_injective.comp Subtype.val_injective) _
    _ ≤ _ := by
      rw [← tsum_subtype, ENNReal.tsum_set_const, ← a.cast_ncard_eq]
      gcongr; simpa using ENNReal.ofReal_le_ofReal b

theorem integral_le_alt (h : IsCompact K) : ∃ C ≥ 0, ∀ (f : L2 ℓ) (g : G ℓ),
    IntegrableOn (fun u => f (u⁻¹ • g)) K ∧ ∫ u in K, ‖f (u⁻¹ • g)‖ ≤ C * ‖f‖ * √(alt g) := by
  obtain ⟨c, b⟩ := lintegral_le_alt h
  refine ⟨√c * √(volume.real K), by positivity, fun f g => ?_⟩
  have m := (Lp.stronglyMeasurable f).measurable
  have k : Measurable fun u : G ℓ => f (u⁻¹ • g) := m.comp (Continuous.measurable (by fun_prop))
  have l := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K) .two_two k.enorm.aemeasurable (g := fun _ => 1) aemeasurable_const
  have e : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖f‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal] <;> simp [Lp.aestronglyMeasurable]
  grw [b (fun x => ‖f x‖ₑ ^ (2 : ℝ)) g (by fun_prop), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e] at l
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_one] at l
  have z := (h.measure_lt_top (μ := volume)).ne
  refine ⟨⟨k.aestronglyMeasurable, l.trans_lt (by finiteness)⟩, ?_⟩
  rw [integral_norm_eq_lintegral_enorm k.aestronglyMeasurable]
  refine (ENNReal.toReal_mono (by finiteness) l).trans_eq ?_
  have q (x : ℝ) : √(ENNReal.ofReal x).toReal = √x := by obtain l | l := le_total 0 x <;> simp [ENNReal.toReal_ofReal', l, Real.sqrt_eq_zero_of_nonpos]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, q, toReal_enorm, Measure.real,
    Real.sqrt_mul' c (zero_le_one.trans (one_le_alt g))]
  ring

theorem value_le_sqrt (h : IsCompact K) (B : ℝ) : ∃ C ≥ 0, ∀ φ : G ℓ → ℝ, (∀ u, |φ u| ≤ K.indicator (fun _ => B) u) →
    ∀ v (g : G ℓ), |value φ v g| ≤ C * ‖v‖ * √(alt g) := by
  obtain ⟨C, z, c⟩ := integral_le_alt h
  refine ⟨|B| * C, by positivity, fun φ b v g => ?_⟩
  obtain ⟨i, l⟩ := c v.toLp g
  refine (norm_integral_le_of_norm_le (G := ℝ) ((integrable_indicator_iff h.measurableSet).2 (i.norm.const_mul |B|))
    (.of_forall fun u => ?_)).trans ?_
  · rw [indicator_mul_left, norm_mul]
    exact mul_le_mul_of_nonneg_right ((b u).trans (indicator_le_indicator (le_abs_self B))) (norm_nonneg _)
  · grw [integral_indicator h.measurableSet, integral_const_mul, l]; simp [mul_assoc]

theorem dilation_upper {Y : ℝ} (h : 0 < Y) (x : ℝ) : dilation Y * upper x = upper (x / Y) * dilation Y := by
  have e : Real.exp (Real.log Y / 2) ^ 2 = Y := by rw [sq, ← Real.exp_add, add_halves, Real.exp_log h]
  refine Subtype.ext (?_ : (dilation Y).1 * (upper x).1 = (upper (x / Y)).1 * (dilation Y).1)
  simp [dilation, Real.exp_neg]; field_simp; rw [e, mul_comm]

theorem alt_horocycle {u} (m : u ∈ U ℓ 1) {Y : ℝ} (h : 1 ≤ Y) (x : ℝ) : alt (u * real (dilation Y * upper x)) = Y := by
  have e : Real.exp (Real.log Y / 2) ^ 2 = Y := by rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by linarith)]
  have k : ((dilation Y * upper x)⁻¹ • UpperHalfPlane.I).im = Y := by
    generalize q : Real.exp (Real.log Y / 2) = t at e
    have z : t ≠ 0 := q ▸ Real.exp_ne_zero _
    rw [UpperHalfPlane.specialLinearGroup_apply]
    have d : (dilation Y).1 = !![t⁻¹, 0; 0, t] := by simp only [dilation, Real.exp_neg, q]
    simp [d]; rw [← e, sq]
  rw [alt_real m (by rwa [k]), k]

end Maass.Automorphic.Decay
