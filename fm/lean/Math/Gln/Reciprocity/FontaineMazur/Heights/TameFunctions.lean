import Gln.Reciprocity.FontaineMazur.Heights.Divisor

open Set Filter Topology MeasureTheory
noncomputable section
namespace FontaineMazurTheory.Heights

structure Tame (f : ℝ → ℝ) : Prop where
  integrable_div : IntegrableOn (fun μ => f μ / μ) (Ioi 0)
  integrable : IntegrableOn f (Ioi 0)

variable {f g : ℝ → ℝ} {A B C D δ lo : ℝ} {ι : Type} {s : Finset ι} {u : ι → ℝ → ℝ}

namespace Tame

theorem zero : Tame fun _ => 0 := ⟨by simp, by simp⟩

theorem add (hf : Tame f) (hg : Tame g) : Tame fun μ => f μ + g μ :=
  ⟨by simp only [add_div]; exact hf.1.add hg.1, hf.2.add hg.2⟩

theorem sub (hf : Tame f) (hg : Tame g) : Tame fun μ => f μ - g μ :=
  ⟨by simp only [sub_div]; exact hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem mul (hf : Tame f) (c : ℝ) : Tame fun μ => c * f μ :=
  ⟨by simp only [mul_div_assoc]; exact hf.1.const_mul c, hf.2.const_mul c⟩

protected theorem abs (hf : Tame f) : Tame fun μ => |f μ| :=
  ⟨IntegrableOn.congr_fun hf.1.abs (fun μ h => by simp only [abs_div, abs_of_pos (mem_Ioi.1 h)])
    measurableSet_Ioi, hf.2.abs⟩

theorem sum (h : ∀ i, Tame (u i)) : Tame fun μ => ∑ i ∈ s, u i μ :=
  ⟨by simp only [Finset.sum_div]; exact integrable_finset_sum _ fun i _ => (h i).1,
    integrable_finset_sum _ fun i _ => (h i).2⟩

theorem deg_add (hf : Tame f) (hg : Tame g) : deg (fun μ => f μ + g μ) = deg f + deg g := by
  simp only [deg, add_div]; exact integral_add hf.1 hg.1

theorem deg_sub (hf : Tame f) (hg : Tame g) : deg (fun μ => f μ - g μ) = deg f - deg g := by
  simp only [deg, sub_div]; exact integral_sub hf.1 hg.1

theorem deg_mul (c : ℝ) (f : ℝ → ℝ) : deg (fun μ => c * f μ) = c * deg f := by
  simp only [deg, mul_div_assoc]; exact integral_const_mul ..

theorem deg_sum (h : ∀ i, Tame (u i)) : deg (fun μ => ∑ i ∈ s, u i μ) = ∑ i ∈ s, deg (u i) := by
  simp only [deg, Finset.sum_div]; exact integral_finset_sum _ fun i _ => (h i).1

theorem deg_mono (hf : Tame f) (hg : Tame g) (le : ∀ μ > 0, f μ ≤ g μ) : deg f ≤ deg g :=
  setIntegral_mono_on hf.1 hg.1 measurableSet_Ioi fun μ h =>
    div_le_div_of_nonneg_right (le μ h) (le_of_lt h)

theorem deg_nonneg (h : ∀ μ, 0 ≤ f μ) : 0 ≤ deg f :=
  setIntegral_nonneg measurableSet_Ioi fun μ pos => div_nonneg (h μ) (le_of_lt pos)

theorem wt_add (hf : Tame f) (hg : Tame g) : wt (fun μ => f μ + g μ) = wt f + wt g :=
  integral_add hf.2 hg.2

theorem wt_sub (hf : Tame f) (hg : Tame g) : wt (fun μ => f μ - g μ) = wt f - wt g :=
  integral_sub hf.2 hg.2

theorem wt_mul (c : ℝ) (f : ℝ → ℝ) : wt (fun μ => c * f μ) = c * wt f := integral_const_mul ..

theorem wt_sum (h : ∀ i, Tame (u i)) : wt (fun μ => ∑ i ∈ s, u i μ) = ∑ i ∈ s, wt (u i) :=
  integral_finset_sum _ fun i _ => (h i).2

theorem wt_mono (hf : Tame f) (hg : Tame g) (le : ∀ μ > 0, f μ ≤ g μ) : wt f ≤ wt g :=
  setIntegral_mono_on hf.2 hg.2 measurableSet_Ioi le

theorem wt_nonneg (h : ∀ μ, 0 ≤ f μ) : 0 ≤ wt f := integral_nonneg h

theorem deg_sub_le (hf : Tame f) (hg : Tame g) : |deg f - deg g| ≤ deg fun μ => |f μ - g μ| := by
  rw [abs_sub_le_iff, ← hf.deg_sub hg, ← hg.deg_sub hf]
  exact ⟨(hf.sub hg).deg_mono (hf.sub hg).abs fun _ _ => le_abs_self _,
    (hg.sub hf).deg_mono (hf.sub hg).abs fun _ _ => (le_abs_self _).trans (abs_sub_comm ..).le⟩

theorem wt_le_mul_deg (hf : Tame f) (nonneg : ∀ μ, 0 ≤ f μ) (high : ∀ μ > C, f μ = 0) :
    wt f ≤ C * deg f := by
  rw [← deg_mul]
  refine setIntegral_mono_on hf.2 (hf.mul C).1 measurableSet_Ioi fun μ pos => ?_
  rcases lt_or_ge C μ with h | h
  · simp [high μ h]
  · rw [le_div_iff₀ pos, mul_comm]; exact mul_le_mul_of_nonneg_right h (nonneg μ)

theorem wt_sub_le (hf : Tame f) (hg : Tame g) (high : ∀ μ > C, f μ = g μ) :
    wt f - wt g ≤ C * deg fun μ => |f μ - g μ| := by
  rw [← hf.wt_sub hg]
  exact ((hf.sub hg).wt_mono (hf.sub hg).abs fun _ _ => le_abs_self _).trans
    ((hf.sub hg).abs.wt_le_mul_deg (fun _ => abs_nonneg _) fun μ h => by simp [high μ h])

private theorem integral_le (hf : IntegrableOn f (Ioi 0)) (pos : 0 ≤ C) (high : ∀ μ > C, f μ ≤ 0) :
    ∫ μ in Ioi 0, f μ ≤ ∫ μ in (0 : ℝ)..C, f μ := by
  rw [← Ioc_union_Ioi_eq_Ioi pos, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi pos)),
    intervalIntegral.integral_of_le pos]
  exact add_le_of_nonpos_right (setIntegral_nonpos measurableSet_Ioi high)

private theorem interval (hf : IntegrableOn f (Ioi 0)) (pos : 0 ≤ δ) (le : δ ≤ C) :
    IntervalIntegrable f volume δ C :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le le).2 (hf.mono_set fun _ h => pos.trans_lt h.1)

theorem wt_le (hf : Tame f) (pos : 0 ≤ C) (le : ∀ μ > 0, f μ ≤ B) (high : ∀ μ > C, f μ ≤ 0) :
    wt f ≤ C * B := by
  refine (integral_le hf.2 pos high).trans ?_
  simpa using intervalIntegral.integral_mono_on_of_le_Ioo (g := fun _ => B) pos
    (interval hf.2 le_rfl pos) intervalIntegrable_const fun μ h => le μ h.1

theorem deg_le (hf : Tame f) (pos : 0 < δ) (le : δ ≤ C) (low : ∀ μ > 0, μ < δ → f μ ≤ A * μ)
    (middle : ∀ μ > δ, f μ ≤ B) (high : ∀ μ > C, f μ ≤ 0) : deg f ≤ δ * A + B * Real.log (C / δ) := by
  have hC := pos.trans_le le
  refine (integral_le hf.1 hC.le fun μ h =>
    div_nonpos_of_nonpos_of_nonneg (high μ h) (hC.trans h).le).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (interval hf.1 le_rfl pos.le)
    (interval hf.1 pos.le le), ← integral_inv_of_pos pos hC, ← intervalIntegral.integral_const_mul]
  refine add_le_add ?_ (intervalIntegral.integral_mono_on_of_le_Ioo le (interval hf.1 pos.le le) ?_
    fun μ h => div_le_div_of_nonneg_right (middle μ h.1) (pos.trans h.1).le)
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo (g := fun _ => A) pos.le
      (interval hf.1 le_rfl pos.le) intervalIntegrable_const fun μ h => (div_le_iff₀ h.1).2 (low μ h.1 h.2)
  · exact (intervalIntegrable_inv_iff.2 (.inr (notMem_uIcc_of_lt pos hC))).const_mul B

theorem deg_le_mul (hf : Tame f) (pos : 0 < δ) (low : ∀ μ > 0, f μ ≤ A * μ) (high : ∀ μ > δ, f μ ≤ 0) :
    deg f ≤ δ * A := by
  simpa using hf.deg_le pos le_rfl (fun μ h _ => low μ h) high high

theorem exists_deg_le (hC : 1 ≤ C) (A : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ T ≥ 0, ∀ f, Tame f →
    (∀ μ > 0, f μ ≤ T * A * μ) → (∀ μ > δ, f μ ≤ T * δ) → (∀ μ > C, f μ ≤ 0) → deg f ≤ T * ε := by
  have cont : Continuous fun δ : ℝ => δ * (A + Real.log C) - δ * Real.log δ :=
    (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  obtain ⟨δ, hδ, small, lt⟩ := (((cont.tendsto' 0 0 (by simp)).eventually_lt_const pos).and
    (eventually_lt_nhds one_pos)).exists_gt
  refine ⟨δ, hδ, fun T hT f hf low middle high =>
    (hf.deg_le hδ (lt.le.trans hC) (fun μ h _ => low μ h) middle high).trans ?_⟩
  rw [Real.log_div (by positivity) hδ.ne']
  linarith [mul_le_mul_of_nonneg_left small.le hT]

theorem of_le (meas : Measurable f) (le : ∀ μ > 0, |f μ| ≤ A * μ) (high : ∀ μ > C, f μ = 0) : Tame f := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (le 1 one_pos)
  have key {g : ℝ → ℝ} {M : ℝ} (meas : Measurable g) (le : ∀ μ ∈ Ioc 0 C, |g μ| ≤ M)
      (high : ∀ μ > C, g μ = 0) : IntegrableOn g (Ioi 0) :=
    (Measure.integrableOn_of_bounded (s := Ioc 0 C) (M := M) (by simp) meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc le)).of_forall_diff_eq_zero measurableSet_Ioi
      fun μ h => high μ (not_le.1 fun le => h.2 ⟨h.1, le⟩)
  refine ⟨key (M := A) (by fun_prop) (fun μ h => ?_) fun μ h => by simp [high μ h],
    key meas (fun μ h => (le μ h.1).trans (mul_le_mul_of_nonneg_left h.2 hA)) high⟩
  rw [abs_div, abs_of_pos h.1, div_le_iff₀ h.1]; exact le μ h.1

end Tame

namespace IsDivisor

theorem eq_zero_above (h : IsDivisor C f) (μ : ℝ) (lt : C < μ) : f μ = 0 :=
  not_not.1 fun ne => (h.support μ ne).2.not_gt lt

theorem tame (h : IsDivisor C f) : Tame f :=
  .of_le h.measurable (fun μ pos => (abs_of_nonneg (h.nonneg μ)).trans_le (h.le μ pos)) h.eq_zero_above

theorem const_nonneg (h : IsDivisor C f) : 0 ≤ C := by simpa using (h.nonneg 1).trans (h.le 1 one_pos)

theorem le_sq (h : IsDivisor C f) (μ : ℝ) : f μ ≤ C ^ 2 := by
  by_cases z : f μ = 0
  · exact z.trans_le (sq_nonneg C)
  · have m := h.support μ z
    nlinarith [h.le μ m.1, m.2, h.const_nonneg]

theorem weaken (h : IsDivisor C f) (le : C ≤ D) : IsDivisor D f :=
  ⟨h.measurable, h.nonneg, fun μ pos => (h.le μ pos).trans (by gcongr),
    fun μ ne => (h.support μ ne).imp_right (·.trans le)⟩

theorem of_le (h : IsDivisor C f) (meas : Measurable g) (nonneg : ∀ μ, 0 ≤ g μ) (le : ∀ μ, g μ ≤ f μ) :
    IsDivisor C g :=
  ⟨meas, nonneg, fun μ pos => (le μ).trans (h.le μ pos),
    fun μ ne => h.support μ (((nonneg μ).lt_of_ne' ne).trans_le (le μ)).ne'⟩

theorem zero (h : 0 ≤ C) : IsDivisor C 0 :=
  ⟨measurable_const, fun _ => le_rfl, fun _ pos => mul_nonneg h pos.le, by simp⟩

theorem add (hf : IsDivisor C f) (hg : IsDivisor D g) : IsDivisor (C + D) (f + g) := by
  refine ⟨hf.measurable.add hg.measurable, fun μ => add_nonneg (hf.nonneg μ) (hg.nonneg μ),
    fun μ pos => (add_le_add (hf.le μ pos) (hg.le μ pos)).trans (add_mul ..).ge, fun μ ne => ?_⟩
  by_cases z : f μ = 0
  · exact (hg.weaken (le_add_of_nonneg_left hf.const_nonneg)).support μ (by simpa [z] using ne)
  · exact (hf.weaken (le_add_of_nonneg_right hg.const_nonneg)).support μ z

theorem smul (h : IsDivisor C f) {t : ℝ} (nonneg : 0 ≤ t) (le : t ≤ 1) : IsDivisor C (t • f) :=
  h.of_le (h.measurable.const_smul t) (fun μ => mul_nonneg nonneg (h.nonneg μ))
    fun μ => mul_le_of_le_one_left (h.nonneg μ) le

theorem eventually (h : IsDivisor C f) : ∀ᶠ D in atTop, IsDivisor D f ∧ ∀ μ, f μ ≤ D := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (C ^ 2)] with D le le'
  exact ⟨h.weaken le, fun μ => (h.le_sq μ).trans le'⟩

end IsDivisor

namespace IsCount

variable {a b : ℝ → ℕ}

theorem eq_zero_above (h : IsCount D lo C a) (μ : ℝ) (lt : C < μ) : a μ = 0 :=
  not_not.1 fun ne => (h.support μ ne).2.not_gt lt

theorem eq_zero_below (h : IsCount D lo C a) (μ : ℝ) (le : μ ≤ lo) : a μ = 0 :=
  not_not.1 fun ne => (h.support μ ne).1.not_ge le

theorem tame (h : IsCount D lo C a) (pos : 0 < lo) : Tame (a ·) := by
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (h.le 0)
  refine .of_le (A := D / lo) (C := C) (measurable_from_top.comp h.measurable) (fun μ hμ => ?_)
    fun μ lt => by simp [h.eq_zero_above μ lt]
  rw [Nat.abs_cast]
  rcases le_total μ lo with le | le
  · rw [h.eq_zero_below μ le, Nat.cast_zero]; positivity
  · exact (h.le μ).trans (by rw [div_mul_eq_mul_div, le_div_iff₀ pos]; gcongr)

theorem weaken {D' lo' C' : ℝ} (h : IsCount D lo C a) (hD : D ≤ D') (hlo : lo' ≤ lo) (hC : C ≤ C') :
    IsCount D' lo' C' a :=
  ⟨h.measurable, fun μ => (h.le μ).trans hD, fun μ ne => Ioc_subset_Ioc hlo hC (h.support μ ne)⟩

theorem below (h : IsCount D lo C a) (meas : Measurable b) (le : ∀ μ, b μ ≤ a μ) : IsCount D lo C b :=
  ⟨meas, fun μ => (Nat.cast_le.2 (le μ)).trans (h.le μ), fun μ ne => h.support μ (by grind)⟩

end IsCount

end FontaineMazurTheory.Heights
