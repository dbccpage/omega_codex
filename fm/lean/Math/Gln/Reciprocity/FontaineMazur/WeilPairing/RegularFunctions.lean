import Gln.Reciprocity.FontaineMazur.WeilPairing.BoundedVariation

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {A B C a b : ℝ} {D E g : ℝ → ℝ}

theorem envelope_pos (u : ℝ) : 0 < envelope u :=
  exp_pos _

@[fun_prop] theorem continuous_envelope : Continuous envelope := by
  unfold envelope; fun_prop

theorem envelope_eq_min (u : ℝ) : envelope u = min (exp (u / 2)) (exp (-(3 / 2) * u)) := by
  rw [envelope, ← exp_monotone.map_min]; congr 1; grind

theorem envelope_le_exp {σ : ℝ} (hσ : σ ∈ Icc (-(3 / 2)) (1 / 2)) (u : ℝ) : envelope u ≤ exp (σ * u) := by
  rw [envelope, exp_le_exp]
  rcases abs_cases u with h | h <;> nlinarith [hσ.1, hσ.2, h.1, h.2]

theorem envelope_le_one (u : ℝ) : envelope u ≤ 1 := by
  simpa using envelope_le_exp (σ := 0) (by norm_num) u

theorem envelope_add_le (u a : ℝ) : envelope (u + a) ≤ exp (3 / 2 * |a|) * envelope u := by
  rw [envelope, envelope, ← exp_add, exp_le_exp]; grind

theorem exp_half_mul_envelope (u : ℝ) : exp (u / 2) * envelope u = exp (-|u|) := by
  rw [envelope, ← exp_add]; ring_nf

theorem reflect_envelope : reflect envelope = envelope := by
  ext u
  rw [reflect, envelope, envelope, ← exp_add, abs_neg]; ring_nf

theorem integrable_exp_mul_envelope {σ : ℝ} (hσ : σ ∈ Ioo (-(1 / 2)) (3 / 2)) :
    Integrable fun u => exp (σ * u) * envelope u := by
  have le {τ} (hτ : τ ∈ Icc (-(3 / 2)) (1 / 2)) (u) : ‖exp (σ * u) * envelope u‖ ≤ exp ((σ + τ) * u) := by
    grw [norm_of_nonneg (by positivity [envelope_pos u]), envelope_le_exp hτ, add_mul, exp_add]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  exact IntegrableOn.union
    ((integrableOn_exp_mul_Iic (by linarith [hσ.1]) 0).mono' (by fun_prop)
      (.of_forall (le (τ := 1 / 2) (by norm_num))))
    ((integrableOn_exp_mul_Ioi (by linarith [hσ.2]) 0).mono' (by fun_prop)
      (.of_forall (le (τ := -(3 / 2)) (by norm_num))))

theorem integrable_envelope : Integrable envelope := by
  simpa using integrable_exp_mul_envelope (σ := 0) (by norm_num)

theorem integrable_exp_neg_abs : Integrable fun u : ℝ => exp (-|u|) :=
  (integrable_exp_mul_envelope (σ := 1 / 2) (by norm_num)).congr
    (.of_forall fun u => by simp only [← exp_half_mul_envelope]; ring_nf)

theorem integral_exp_neg_abs : ∫ u : ℝ, exp (-|u|) = 2 := by
  rw [integral_comp_abs (f := fun u => exp (-u)), integral_exp_neg_Ioi_zero, mul_one]

theorem exists_eq_zero_of_hasCompactSupport (h : HasCompactSupport D) : ∃ R > 0, ∀ u, R ≤ |u| → D u = 0 := by
  simpa using h.exists_pos_le_norm

theorem hasCompactSupport_of_eq_zero {R : ℝ} (h : ∀ u, R < |u| → D u = 0) : HasCompactSupport D :=
  .intro (isCompact_Icc (a := -R) (b := R)) fun u hu => h u (by grind)

@[simp] theorem reflect_reflect (D : ℝ → ℝ) : reflect (reflect D) = D := by
  ext u; simp [reflect, exp_neg]

theorem reflect_add (D E : ℝ → ℝ) : reflect (D + E) = reflect D + reflect E := by
  ext u; simp [reflect, mul_add]

theorem reflect_smul (c : ℝ) (D : ℝ → ℝ) : reflect (c • D) = c • reflect D := by
  ext u; simp [reflect, mul_left_comm]

theorem reflect_nonneg (h : 0 ≤ D) : 0 ≤ reflect D :=
  fun _ => mul_nonneg (exp_pos _).le (h _)

theorem block_apply (a b u : ℝ) : block a b u = if a < u ∧ u ≤ b then 1 else 0 := by
  simp [block, indicator_apply]

theorem block_nonneg (a b : ℝ) : 0 ≤ block a b :=
  fun u => by rw [block_apply]; split_ifs <;> simp

theorem translate_block (c a b : ℝ) : translate c (block a b) = block (a + c) (b + c) := by
  ext u; simp only [translate_apply, block_apply]; grind

theorem block_add_block {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : block a b + block b c = block a c := by
  ext u; simp only [Pi.add_apply, block_apply]; grind

namespace RegularBy

theorem regular (hD : RegularBy C D) : Regular D :=
  ⟨C, hD⟩

theorem nonneg (hD : RegularBy C D) : 0 ≤ C :=
  hD.variation.nonneg

theorem abs_le_const (hD : RegularBy C D) (u : ℝ) : |D u| ≤ C :=
  (hD.abs_le u).trans (mul_le_of_le_one_right hD.nonneg (envelope_le_one u))

theorem abs_le_exp (hD : RegularBy C D) {σ : ℝ} (hσ : σ ∈ Icc (-(3 / 2)) (1 / 2)) (u : ℝ) :
    |D u| ≤ C * exp (σ * u) :=
  (hD.abs_le u).trans (mul_le_mul_of_nonneg_left (envelope_le_exp hσ u) hD.nonneg)

theorem abs_exp_half_mul_le (hD : RegularBy C D) (u : ℝ) : |exp (u / 2) * D u| ≤ C * exp (-|u|) := by
  grw [abs_mul, abs_exp, hD.abs_le, mul_left_comm, exp_half_mul_envelope]

theorem abs_exp_half_mul_le_const (hD : RegularBy C D) (u : ℝ) : |exp (u / 2) * D u| ≤ C :=
  (hD.abs_exp_half_mul_le u).trans (mul_le_of_le_one_right hD.nonneg (by simp))

theorem mono (hD : RegularBy A D) (h : A ≤ B) : RegularBy B D :=
  ⟨fun u => (hD.abs_le u).trans (mul_le_mul_of_nonneg_right h (envelope_pos u).le), hD.variation.mono h⟩

theorem zero : RegularBy 0 0 :=
  ⟨by simp, by simpa using VariationLE.const 0⟩

private theorem abs_le_add (hD : RegularBy A D) (hE : RegularBy B E) {x u : ℝ} (h : |x| ≤ |D u| + |E u|) :
    |x| ≤ (A + B) * envelope u := by
  linarith [hD.abs_le u, hE.abs_le u]

theorem add (hD : RegularBy A D) (hE : RegularBy B E) : RegularBy (A + B) (D + E) :=
  ⟨fun _ => abs_le_add hD hE (abs_add_le ..), by simpa [mul_add] using hD.variation.add hE.variation⟩

theorem neg (hD : RegularBy A D) : RegularBy A (-D) :=
  ⟨by simpa using hD.abs_le, by simpa using hD.variation.neg⟩

theorem sub (hD : RegularBy A D) (hE : RegularBy B E) : RegularBy (A + B) (D - E) :=
  sub_eq_add_neg D E ▸ hD.add hE.neg

theorem smul (hD : RegularBy A D) (c : ℝ) : RegularBy (|c| * A) (c • D) :=
  ⟨fun u => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, hD.abs_le, mul_assoc],
    by simpa [mul_left_comm] using hD.variation.const_mul c⟩

theorem sup (hD : RegularBy A D) (hE : RegularBy B E) : RegularBy (A + B) (D ⊔ E) :=
  ⟨fun u => abs_le_add hD hE (by simp only [Pi.sup_apply]; grind),
    by simpa [mul_max_of_nonneg, exp_nonneg] using hD.variation.max hE.variation⟩

theorem inf (hD : RegularBy A D) (hE : RegularBy B E) : RegularBy (A + B) (D ⊓ E) :=
  ⟨fun u => abs_le_add hD hE (by simp only [Pi.inf_apply]; grind),
    by simpa [mul_min_of_nonneg, exp_nonneg] using hD.variation.min hE.variation⟩

protected theorem translate (hD : RegularBy A D) (a : ℝ) : RegularBy (exp (3 / 2 * |a|) * A) (translate a D) := by
  have hA := hD.nonneg
  refine ⟨fun u => ?_, ((hD.variation.comp_monotone (g := (· - a)) fun _ _ h => by simpa).const_mul
    (exp (a / 2))).congr (fun u => ?_) ?_⟩
  · grw [translate_apply, hD.abs_le, sub_eq_add_neg, envelope_add_le, abs_neg]
    linarith
  · rw [← mul_assoc, ← exp_add, translate_apply]; ring_nf
  · rw [abs_exp]; gcongr ?_ * _; rw [exp_le_exp]; grind

protected theorem reflect (hD : RegularBy A D) : RegularBy A (reflect D) := by
  refine ⟨fun u => ?_, (hD.variation.comp_antitone (g := (-·)) fun _ _ h => by simpa).congr
    (fun u => ?_) le_rfl⟩
  · grw [reflect, abs_mul, abs_exp, hD.abs_le, mul_left_comm, ← congrFun reflect_envelope u]; rfl
  · rw [reflect, ← mul_assoc, ← exp_add]; ring_nf

theorem mul (hD : RegularBy A D) (hg : VariationLE B g) (hb : ∀ u, |g u| ≤ b) : RegularBy ((b + B) * A) (D * g) := by
  refine ⟨fun u => ?_, (hD.variation.mul hg hD.abs_exp_half_mul_le_const hb).congr
    (fun u => by simp [mul_assoc]) (by linarith)⟩
  rw [Pi.mul_apply, abs_mul, mul_assoc, mul_comm]
  have le : |g u| ≤ b + B := by linarith [hb u, hg.nonneg]
  exact mul_le_mul le (hD.abs_le u) (abs_nonneg _) ((abs_nonneg _).trans le)

theorem of_variationLE {R : ℝ} (hD : VariationLE A D) (hR : 0 ≤ R) (h : ∀ u, R < |u| → D u = 0) :
    RegularBy (2 * exp (3 / 2 * R) * A) D := by
  have hA := hD.nonneg
  refine ⟨fun u => ?_, (hD.exp_mul (b := R) (σ := 1 / 2) (fun u hu => h u (by grind)) (by norm_num)).congr
    (fun u => by ring_nf) (by gcongr; norm_num)⟩
  rcases le_or_gt |u| R with hu | hu
  · have h1 := hD.abs_le_of_eq_zero (h (R + 1) (by grind)) u
    have h2 : 1 ≤ exp (3 / 2 * R) * envelope u := by rw [envelope, ← exp_add, one_le_exp_iff]; grind
    nlinarith
  · rw [h u hu, abs_zero]; positivity [envelope_pos u]

end RegularBy

namespace Regular

theorem zero : Regular 0 :=
  RegularBy.zero.regular

theorem add (hD : Regular D) (hE : Regular E) : Regular (D + E) :=
  (hD.choose_spec.add hE.choose_spec).regular

theorem neg (hD : Regular D) : Regular (-D) :=
  hD.choose_spec.neg.regular

theorem sub (hD : Regular D) (hE : Regular E) : Regular (D - E) :=
  (hD.choose_spec.sub hE.choose_spec).regular

theorem smul (hD : Regular D) (c : ℝ) : Regular (c • D) :=
  (hD.choose_spec.smul c).regular

theorem sup (hD : Regular D) (hE : Regular E) : Regular (D ⊔ E) :=
  (hD.choose_spec.sup hE.choose_spec).regular

theorem inf (hD : Regular D) (hE : Regular E) : Regular (D ⊓ E) :=
  (hD.choose_spec.inf hE.choose_spec).regular

protected theorem abs (hD : Regular D) : Regular |D| :=
  hD.sup hD.neg

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (D i)) : Regular (∑ i ∈ s, D i) :=
  Finset.sum_induction _ Regular (fun _ _ => add) zero h

protected theorem translate (hD : Regular D) (a : ℝ) : Regular (translate a D) :=
  (hD.choose_spec.translate a).regular

protected theorem reflect (hD : Regular D) : Regular (reflect D) :=
  hD.choose_spec.reflect.regular

theorem mul (hD : Regular D) (hg : VariationLE B g) : Regular (D * g) :=
  (hD.choose_spec.mul hg (b := |g 0| + B) fun u => by have := hg.abs_sub_le 0 u; grind).regular

protected theorem indicator (hD : Regular D) {s : Set ℝ} (hs : s.OrdConnected) : Regular (s.indicator D) := by
  convert hD.mul (.indicator_one hs) using 1
  ext u; by_cases h : u ∈ s <;> simp [h]

theorem of_variationLE (hD : VariationLE A D) (h : HasCompactSupport D) : Regular D := by
  obtain ⟨R, hR, h⟩ := exists_eq_zero_of_hasCompactSupport h
  exact (RegularBy.of_variationLE hD hR.le fun u hu => h u hu.le).regular

theorem exists_variationLE (hD : Regular D) (h : HasCompactSupport D) : ∃ C, VariationLE C D := by
  obtain ⟨R, hR, h⟩ := exists_eq_zero_of_hasCompactSupport h
  obtain ⟨C, hD⟩ := hD
  have anti : Antitone fun u : ℝ => -u := fun _ _ h => by simpa
  refine ⟨_, (((hD.variation.comp_antitone anti).exp_mul (b := R) (σ := 1 / 2)
    (fun u hu => by simp [h (-u) (by grind)]) (by norm_num)).comp_antitone anti).congr (fun u => ?_) le_rfl⟩
  rw [← mul_assoc, ← exp_add]; ring_nf; simp

theorem of_lipschitzWith {K : NNReal} (hD : LipschitzWith K D) (h : HasCompactSupport D) : Regular D := by
  obtain ⟨R, hR, h'⟩ := exists_eq_zero_of_hasCompactSupport h
  exact of_variationLE (.of_lipschitzWith hD (neg_le_self hR.le) fun u hu => h' u (by grind)) h

theorem of_hasDerivAt (h : ∀ u, HasDerivAt D (g u) u) (hD : ∀ u, |D u| ≤ A * envelope u)
    (hg : ∀ u, |g u| ≤ B * envelope u) : Regular D := by
  have mD : Continuous D := continuous_iff_continuousAt.2 fun u => (h u).continuousAt
  have mg : Measurable g := (funext fun u => (h u).deriv : deriv D = g) ▸ measurable_deriv D
  have var := VariationLE.of_hasDerivAt (f := fun u => exp (u / 2) * D u)
    (g := fun u => exp (u / 2) * (D u / 2 + g u))
    (fun u => (((hasDerivAt_id' u).div_const 2).exp.mul (h u)).congr_deriv (by ring))
    ((integrable_exp_neg_abs.const_mul (A + B)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun u => by
        rw [norm_eq_abs, abs_mul, abs_exp, ← exp_half_mul_envelope, mul_left_comm]
        gcongr
        have := hD u; have := hg u; grind))
  exact ⟨max A _, fun u => (hD u).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (envelope_pos u).le),
    var.mono (le_max_right ..)⟩

protected theorem block (a b : ℝ) : Regular (block a b) :=
  of_variationLE (.block a b) (.intro (isCompact_Icc (a := a) (b := b)) fun u hu => by
    rw [block_apply]; grind)

private theorem eq_mul (D : ℝ → ℝ) : D = fun u => exp (-(u / 2)) * (exp (u / 2) * D u) := by
  ext u; simp [exp_neg]

protected theorem measurable (hD : Regular D) : Measurable D := by
  rw [eq_mul D]
  exact Measurable.mul (by fun_prop) hD.choose_spec.variation.measurable

theorem countable_not_continuousAt (hD : Regular D) : {u | ¬ContinuousAt D u}.Countable := by
  refine Countable.mono ?_ hD.choose_spec.variation.countable_not_continuousAt
  intro u hu h
  apply hu
  rw [eq_mul D]
  exact ContinuousAt.mul (by fun_prop) h

theorem ae_continuousAt (hD : Regular D) : ∀ᵐ u, ContinuousAt D u :=
  hD.countable_not_continuousAt.measure_zero _

theorem exists_abs_le (hD : Regular D) : ∃ C, ∀ u, |D u| ≤ C :=
  hD.imp fun _ h => h.abs_le_const

theorem integrable_exp_const_mul (hD : Regular D) {σ : ℝ} (hσ : σ ∈ Ioo (-(1 / 2)) (3 / 2)) :
    Integrable fun u => exp (σ * u) * D u := by
  have := hD.measurable
  obtain ⟨C, hD⟩ := hD
  refine ((integrable_exp_mul_envelope hσ).const_mul C).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun u => ?_)
  grw [norm_eq_abs, abs_mul, abs_exp, hD.abs_le, mul_left_comm]

theorem integrable_exp_half_mul (hD : Regular D) : Integrable fun u => exp (u / 2) * D u := by
  simpa [div_eq_inv_mul] using hD.integrable_exp_const_mul (σ := 2⁻¹) (by norm_num)

protected theorem integrable (hD : Regular D) : Integrable D := by
  simpa using hD.integrable_exp_const_mul (σ := 0) (by norm_num)

theorem integrable_exp_mul (hD : Regular D) : Integrable fun u => exp u * D u := by
  simpa using hD.integrable_exp_const_mul (σ := 1) (by norm_num)

end Regular

@[simp] theorem deg_zero : deg 0 = 0 := by
  simp [deg]

theorem deg_add (hD : Regular D) (hE : Regular E) : deg (D + E) = deg D + deg E :=
  integral_add hD.integrable hE.integrable

theorem deg_sub (hD : Regular D) (hE : Regular E) : deg (D - E) = deg D - deg E :=
  integral_sub hD.integrable hE.integrable

@[simp] theorem deg_neg (D : ℝ → ℝ) : deg (-D) = -deg D :=
  integral_neg D

@[simp] theorem deg_smul (c : ℝ) (D : ℝ → ℝ) : deg (c • D) = c * deg D :=
  integral_const_mul c D

theorem deg_sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (D i)) :
    deg (∑ i ∈ s, D i) = ∑ i ∈ s, deg (D i) := by
  simp only [deg, Finset.sum_apply]
  exact integral_finsetSum s fun i hi => (h i hi).integrable

@[simp] theorem deg_translate (a : ℝ) (D : ℝ → ℝ) : deg (translate a D) = deg D :=
  integral_sub_right_eq_self D a

@[simp] theorem deg_reflect (D : ℝ → ℝ) : deg (reflect D) = wt D :=
  integral_neg_eq_self (fun u => exp u * D u) _

theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D :=
  integral_nonneg h

theorem deg_mono (hD : Regular D) (hE : Regular E) (h : D ≤ E) : deg D ≤ deg E :=
  integral_mono hD.integrable hE.integrable h

theorem deg_block (h : a ≤ b) : deg (block a b) = b - a := by
  simp [deg, block, integral_indicator_one, h]

@[simp] theorem wt_zero : wt 0 = 0 := by
  simp [wt]

theorem wt_add (hD : Regular D) (hE : Regular E) : wt (D + E) = wt D + wt E := by
  simpa [wt, mul_add] using integral_add hD.integrable_exp_mul hE.integrable_exp_mul

theorem wt_sub (hD : Regular D) (hE : Regular E) : wt (D - E) = wt D - wt E := by
  simpa [wt, mul_sub] using integral_sub hD.integrable_exp_mul hE.integrable_exp_mul

@[simp] theorem wt_neg (D : ℝ → ℝ) : wt (-D) = -wt D := by
  simp [wt, integral_neg]

@[simp] theorem wt_smul (c : ℝ) (D : ℝ → ℝ) : wt (c • D) = c * wt D := by
  rw [← deg_reflect, reflect_smul, deg_smul, deg_reflect]

theorem wt_sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (D i)) :
    wt (∑ i ∈ s, D i) = ∑ i ∈ s, wt (D i) := by
  simp only [wt, Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum s fun i hi => (h i hi).integrable_exp_mul

@[simp] theorem wt_translate (a : ℝ) (D : ℝ → ℝ) : wt (translate a D) = exp a * wt D := by
  rw [wt, wt, ← integral_const_mul, ← integral_add_left_eq_self _ a]
  simp [exp_add, mul_assoc]

@[simp] theorem wt_reflect (D : ℝ → ℝ) : wt (reflect D) = deg D := by
  rw [← deg_reflect, reflect_reflect]

theorem wt_nonneg (h : 0 ≤ D) : 0 ≤ wt D :=
  deg_reflect D ▸ deg_nonneg (reflect_nonneg h)

theorem wt_mono (hD : Regular D) (hE : Regular E) (h : D ≤ E) : wt D ≤ wt E :=
  integral_mono hD.integrable_exp_mul hE.integrable_exp_mul fun u =>
    mul_le_mul_of_nonneg_left (h u) (exp_pos u).le

theorem wt_block (h : a ≤ b) : wt (block a b) = exp b - exp a := by
  rw [← integral_exp, intervalIntegral.integral_of_le h, ← integral_indicator measurableSet_Ioc, wt]
  simp [block, indicator_apply]

theorem wt_le_exp_mul_deg (hD : Regular D) (h0 : 0 ≤ D) (h : ∀ u, b < u → D u = 0) : wt D ≤ exp b * deg D := by
  rw [deg, ← integral_const_mul]
  refine integral_mono hD.integrable_exp_mul (hD.integrable.const_mul _) fun u => ?_
  rcases le_or_gt u b with hu | hu
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hu) (h0 u)
  · simp [h u hu]

theorem exp_mul_deg_le_wt (hD : Regular D) (h0 : 0 ≤ D) (h : ∀ u, u < a → D u = 0) : exp a * deg D ≤ wt D := by
  rw [deg, ← integral_const_mul]
  refine integral_mono (hD.integrable.const_mul _) hD.integrable_exp_mul fun u => ?_
  rcases le_or_gt a u with hu | hu
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hu) (h0 u)
  · simp [h u hu]

end FontaineMazurTheory.Weil
