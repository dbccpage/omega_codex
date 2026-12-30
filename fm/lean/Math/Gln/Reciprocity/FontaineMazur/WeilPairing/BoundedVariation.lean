import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil.VariationLE

variable {A B C a b : ℝ} {f g k : ℝ → ℝ}

theorem nonneg (hf : VariationLE C f) : 0 ≤ C := by
  obtain ⟨V, hV, -⟩ := hf
  exact (hV 0).1.trans (hV 0).2

theorem mono (hf : VariationLE A f) (h : A ≤ B) : VariationLE B f := by
  obtain ⟨V, hV, hf⟩ := hf
  exact ⟨V, fun u => ⟨(hV u).1, (hV u).2.trans h⟩, hf⟩

theorem congr (hf : VariationLE A f) (h : ∀ u, f u = g u) (hAB : A ≤ B) : VariationLE B g :=
  funext h ▸ hf.mono hAB

theorem const (c : ℝ) : VariationLE 0 fun _ => c :=
  ⟨0, by simp, by simp⟩

theorem abs_sub_le (hf : VariationLE C f) (u v : ℝ) : |f v - f u| ≤ C := by
  obtain ⟨V, hV, hf⟩ := hf
  rcases le_total u v with h | h
  · linarith [hf u v h, (hV u).1, (hV v).2]
  · rw [abs_sub_comm]
    linarith [hf v u h, (hV v).1, (hV u).2]

theorem of_le₂ (hf : VariationLE A f) (hg : VariationLE B g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u v, u ≤ v → |k v - k u| ≤ a * |f v - f u| + b * |g v - g u|) :
    VariationLE (a * A + b * B) k := by
  obtain ⟨V, hV, hf⟩ := hf
  obtain ⟨W, hW, hg⟩ := hg
  refine ⟨fun u => a * V u + b * W u, fun u => ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hV u).1) (mul_nonneg hb (hW u).1)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hV u).2 ha) (mul_le_mul_of_nonneg_left (hW u).2 hb)
  · nlinarith [h u v huv, hf u v huv, hg u v huv]

theorem of_le (hf : VariationLE A f) (ha : 0 ≤ a)
    (h : ∀ u v, u ≤ v → |k v - k u| ≤ a * |f v - f u|) : VariationLE (a * A) k := by
  simpa using hf.of_le₂ (k := k) hf ha le_rfl (by simpa using h)

theorem of_le_add (hf : VariationLE A f) (hg : VariationLE B g)
    (h : ∀ u v, |k v - k u| ≤ |f v - f u| + |g v - g u|) : VariationLE (A + B) k := by
  simpa using hf.of_le₂ (k := k) hg zero_le_one zero_le_one fun u v _ => by simpa using h u v

theorem add (hf : VariationLE A f) (hg : VariationLE B g) : VariationLE (A + B) fun u => f u + g u :=
  hf.of_le_add hg fun u v => by grind

theorem neg (hf : VariationLE A f) : VariationLE A fun u => -f u := by
  simpa using hf.of_le (k := fun u => -f u) zero_le_one fun u v _ => by grind

theorem sub (hf : VariationLE A f) (hg : VariationLE B g) : VariationLE (A + B) fun u => f u - g u :=
  hf.of_le_add hg fun u v => by grind

theorem const_mul (hf : VariationLE A f) (c : ℝ) : VariationLE (|c| * A) fun u => c * f u :=
  hf.of_le (abs_nonneg c) fun u v _ => by rw [← mul_sub, abs_mul]

protected theorem max (hf : VariationLE A f) (hg : VariationLE B g) : VariationLE (A + B) fun u => max (f u) (g u) :=
  hf.of_le_add hg fun u v => by grind

protected theorem min (hf : VariationLE A f) (hg : VariationLE B g) : VariationLE (A + B) fun u => min (f u) (g u) :=
  hf.of_le_add hg fun u v => by grind

protected theorem abs (hf : VariationLE A f) : VariationLE A fun u => |f u| := by
  simpa using hf.of_le (k := fun u => |f u|) zero_le_one fun u v _ => by grind

theorem mul (hf : VariationLE A f) (hg : VariationLE B g) (ha : ∀ u, |f u| ≤ a) (hb : ∀ u, |g u| ≤ b) :
    VariationLE (b * A + a * B) fun u => f u * g u := by
  refine hf.of_le₂ hg ((abs_nonneg _).trans (hb 0)) ((abs_nonneg _).trans (ha 0)) fun u v _ => ?_
  rw [show f v * g v - f u * g u = g v * (f v - f u) + f u * (g v - g u) by ring]
  grw [abs_add_le, abs_mul, abs_mul, ha u, hb v]

theorem sum {ι : Type*} (s : Finset ι) {C : ι → ℝ} {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, VariationLE (C i) (f i)) :
    VariationLE (∑ i ∈ s, C i) fun u => ∑ i ∈ s, f i u := by
  induction s using Finset.cons_induction with
  | empty => simpa using const 0
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem comp_monotone (hf : VariationLE A f) (hg : Monotone g) : VariationLE A fun u => f (g u) := by
  obtain ⟨V, hV, hf⟩ := hf
  exact ⟨fun u => V (g u), fun u => hV _, fun u v h => hf _ _ (hg h)⟩

theorem comp_antitone (hf : VariationLE A f) (hg : Antitone g) : VariationLE A fun u => f (g u) := by
  obtain ⟨V, hV, hf⟩ := hf
  refine ⟨fun u => A - V (g u), fun u => ⟨?_, ?_⟩, fun u v h => ?_⟩
  · linarith [(hV (g u)).2]
  · linarith [(hV (g u)).1]
  · rw [abs_sub_comm]
    linarith [hf _ _ (hg h)]

theorem of_monotone (hf : Monotone f) (h : ∀ u, f u ∈ Icc a b) : VariationLE (b - a) f :=
  ⟨fun u => f u - a, fun u => ⟨by linarith [(h u).1], by linarith [(h u).2]⟩, fun u v huv => by
    rw [abs_of_nonneg (sub_nonneg.2 (hf huv))]; linarith⟩

theorem of_antitone (hf : Antitone f) (h : ∀ u, f u ∈ Icc a b) : VariationLE (b - a) f :=
  ⟨fun u => b - f u, fun u => ⟨by linarith [(h u).2], by linarith [(h u).1]⟩, fun u v huv => by
    rw [abs_of_nonpos (sub_nonpos.2 (hf huv))]; linarith⟩

theorem of_le_integral (hg : Integrable g) (h0 : 0 ≤ g) (h : ∀ u v, u ≤ v → |f v - f u| ≤ ∫ t in u..v, g t) :
    VariationLE (∫ t, g t) f :=
  ⟨fun u => ∫ t in Iic u, g t, fun _ => ⟨integral_nonneg h0, setIntegral_le_integral hg (.of_forall h0)⟩,
    fun u v huv => (h u v huv).trans
      (intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn).ge⟩

theorem of_hasDerivAt (h : ∀ u, HasDerivAt f (g u) u) (hg : Integrable g) : VariationLE (∫ t, |g t|) f := by
  refine of_le_integral hg.abs (fun _ => abs_nonneg _) fun u v huv => ?_
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) hg.intervalIntegrable]
  exact intervalIntegral.abs_integral_le_integral_abs huv

theorem of_lipschitzWith {K : NNReal} (hf : LipschitzWith K f) (hab : a ≤ b) (h : ∀ u ∉ Icc a b, f u = 0) :
    VariationLE (K * (b - a)) f := by
  have zero : EqOn f 0 (closure (Icc a b)ᶜ) := EqOn.closure h hf.continuous continuous_const
  rw [closure_compl, interior_Icc] at zero
  have clamp (u) : f (max a (min u b)) = f u := by
    by_cases hu : u ∈ Ioo a b
    · congr 1; grind
    · rw [zero hu, zero (by grind)]; rfl
  refine (of_monotone (f := fun u => max a (min u b)) (fun u v _ => by grind) fun u => by grind).of_le
    K.2 fun u v _ => ?_
  rw [← clamp u, ← clamp v]
  exact hf.dist_le_mul _ _

theorem of_eVariationOn (hC : 0 ≤ C) (h : eVariationOn f univ ≤ .ofReal C) : VariationLE C f := by
  have le (s) : eVariationOn f s ≤ .ofReal C := (eVariationOn.mono f (subset_univ s)).trans h
  have fin (s) : eVariationOn f s ≠ ⊤ := ne_top_of_le_ne_top (by simp) (le s)
  refine ⟨fun u => (eVariationOn f (Iic u)).toReal,
    fun u => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hC (le _)⟩, fun u v huv => ?_⟩
  have h1 := eVariationOn.add_le_union f (s := Iic u) (t := Icc u v) fun x hx y hy => hx.trans hy.1
  rw [Iic_union_Icc_eq_Iic huv] at h1
  have h2 := ENNReal.toReal_mono (fin _) h1
  rw [ENNReal.toReal_add (fin _) (fin _)] at h2
  have h3 : |f v - f u| ≤ _ :=
    BoundedVariationOn.dist_le (fin (Icc u v)) (right_mem_Icc.2 huv) (left_mem_Icc.2 huv)
  linarith

theorem indicator_one {s : Set ℝ} (hs : s.OrdConnected) : VariationLE 2 (s.indicator 1) := by
  classical
  have h1 : VariationLE (1 - 0) fun u => if u ∈ upperClosure s then 1 else 0 :=
    of_monotone (fun u v h => by
      have : u ∈ upperClosure s → v ∈ upperClosure s := (upperClosure s).upper h
      split_ifs <;> first | (norm_num; done) | tauto) fun u => by split_ifs <;> norm_num
  have h2 : VariationLE (1 - 0) fun u => if u ∈ lowerClosure s then 1 else 0 :=
    of_antitone (fun u v h => by
      have : v ∈ lowerClosure s → u ∈ lowerClosure s := (lowerClosure s).lower h
      split_ifs <;> first | (norm_num; done) | tauto) fun u => by split_ifs <;> norm_num
  refine (h1.min h2).congr (fun u => ?_) (by norm_num)
  have : u ∈ s ↔ u ∈ upperClosure s ∧ u ∈ lowerClosure s :=
    ⟨fun h => ⟨⟨u, h, le_rfl⟩, u, h, le_rfl⟩, fun ⟨⟨x, hx, h⟩, y, hy, h'⟩ => hs.out hx hy ⟨h, h'⟩⟩
  by_cases ha : u ∈ upperClosure s <;> by_cases hb : u ∈ lowerClosure s <;>
    simp only [indicator_apply, this, ha, hb] <;> simp

protected theorem block (a b : ℝ) : VariationLE 2 (block a b) :=
  indicator_one ordConnected_Ioc

theorem abs_le_of_eq_zero (hf : VariationLE A f) (h : f a = 0) (u : ℝ) : |f u| ≤ A := by
  simpa [h] using hf.abs_sub_le a u

theorem exp_mul (hf : VariationLE A f) (h : ∀ u, b < u → f u = 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    VariationLE (2 * exp (σ * b) * A) fun u => exp (σ * u) * f u := by
  have le (u) : exp (σ * min u b) ≤ exp (σ * b) := by gcongr; exact min_le_right ..
  have h1 : VariationLE (exp (σ * b) - 0) fun u => exp (σ * min u b) :=
    of_monotone (fun u v _ => by gcongr) fun u => ⟨(exp_pos _).le, le u⟩
  refine (h1.mul hf (a := exp (σ * b)) (fun u => by rw [abs_exp]; exact le u)
    (hf.abs_le_of_eq_zero (h (b + 1) (by simp)))).congr (fun u => ?_) (by linarith)
  rcases le_or_gt u b with hu | hu
  · rw [min_eq_left hu]
  · simp [h u hu]

theorem exists_monotone (hf : VariationLE A f) : ∃ g k : ℝ → ℝ, Monotone g ∧ Monotone k ∧ f = g - k := by
  obtain ⟨V, -, hf⟩ := hf
  exact ⟨fun u => f u + V u, V, fun u v h => by have := hf u v h; grind,
    fun u v h => by have := hf u v h; grind, by ext; simp⟩

protected theorem measurable (hf : VariationLE A f) : Measurable f := by
  obtain ⟨g, k, hg, hk, rfl⟩ := hf.exists_monotone
  exact hg.measurable.sub hk.measurable

theorem countable_not_continuousAt (hf : VariationLE A f) : {u | ¬ContinuousAt f u}.Countable := by
  obtain ⟨g, k, hg, hk, rfl⟩ := hf.exists_monotone
  refine (hg.countable_not_continuousAt.union hk.countable_not_continuousAt).mono fun u hu => ?_
  by_contra h
  simp only [mem_union, mem_setOf_eq, not_or, not_not] at h
  exact hu (h.1.sub h.2)

private theorem shift_aux (hf : VariationLE A f) (h : ℝ) :
    Integrable (fun u => f (u + h) - f u) ∧ ∫ u, |f (u + h) - f u| ≤ A * |h| := by
  wlog hh : 0 ≤ h generalizing h
  · obtain ⟨h1, h2⟩ := this (-h) (by linarith)
    rw [← integral_add_right_eq_self _ h] at h2
    exact ⟨(h1.comp_add_right h).neg.congr (.of_forall fun u => by simp),
      by simpa [abs_sub_comm] using h2⟩
  have meas := hf.measurable
  obtain ⟨V, hV, hf⟩ := hf
  have mV : Monotone V := fun u v h => by have := hf u v h; grind
  have mV' : Monotone fun u => V (u + h) := fun u v _ => mV (by linarith)
  have le (u) : |f (u + h) - f u| ≤ V (u + h) - V u := hf _ _ (by linarith)
  have bound (R : ℝ) : ∫ u in -R..R, V (u + h) - V u ≤ A * h := by
    rw [intervalIntegral.integral_sub mV'.intervalIntegrable mV.intervalIntegrable,
      intervalIntegral.integral_comp_add_right V, intervalIntegral.integral_interval_sub_interval_comm'
        mV.intervalIntegrable mV.intervalIntegrable mV.intervalIntegrable]
    have h1 : ∫ u in R..R + h, V u ≤ ∫ _ in R..R + h, A := intervalIntegral.integral_mono
      (by linarith) mV.intervalIntegrable intervalIntegrable_const fun u => (hV u).2
    have h2 : 0 ≤ ∫ u in -R..-R + h, V u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => (hV u).1
    simp at h1
    linarith
  have int : Integrable fun u => V (u + h) - V u := by
    refine integrable_of_intervalIntegral_norm_bounded (A * h) (fun R : ℝ =>
      (mV'.intervalIntegrable.sub mV.intervalIntegrable).1) tendsto_neg_atTop_atBot tendsto_id
      (.of_forall fun R => ?_)
    simpa only [Real.norm_of_nonneg ((abs_nonneg _).trans (le _)), id] using bound R
  have int' : Integrable fun u => f (u + h) - f u :=
    int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall le)
  rw [abs_of_nonneg hh]
  exact ⟨int', (integral_mono int'.abs int le).trans
    (le_of_tendsto' (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id) bound)⟩

theorem integrable_sub (hf : VariationLE A f) (h : ℝ) : Integrable fun u => f (u + h) - f u :=
  (shift_aux hf h).1

theorem integral_abs_sub_le (hf : VariationLE A f) (h : ℝ) : ∫ u, |f (u + h) - f u| ≤ A * |h| :=
  (shift_aux hf h).2

end FontaineMazurTheory.Weil.VariationLE
