import Gln.Reciprocity.FontaineMazur.Cover.FreeDivisor.Basic
import Gln.Reciprocity.FontaineMazur.Cover.FreeDivisor.Maurey
import Gln.Reciprocity.FontaineMazur.Cover.FreeDivisor.MatrixCoefficients

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover.Free

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {R C : ℝ} {f : Pt K → ℝ}

variable (K) in
def strip (R : ℝ) : Set (Pt K) := {x | |x.u| ≤ R}

theorem isCompact_strip (R : ℝ) : IsCompact (strip K R) := by
  convert Pt.isCompact_preimage_u (K := K) (isCompact_Icc (a := -R) (b := R))
  ext; simp [strip, abs_le]

instance : IsFiniteMeasure (volume.restrict (strip K R)) := isFiniteMeasure_restrict.2 (isCompact_strip R).measure_ne_top

theorem exists_measurable (hf : IsDivisor f) : ∃ g, Measurable g ∧ IsDivisor g ∧ g ≤ f ∧ g =ᵐ[volume] f := by
  obtain ⟨g, mg, e⟩ := hf.2.aemeasurable
  obtain ⟨s, ae, ms, eq⟩ := Eventually.exists_measurable_mem e
  exact ⟨s.indicator f, indicator_congr eq ▸ mg.indicator ms, hf.indicator ms, indicator_le_self' fun x _ => hf.1 x,
    eventually_of_mem ae fun _ h => indicator_of_mem h _⟩

theorem exists_isMeanOf (R : ℝ) (C0 : 0 < C) : ∃ M > (0 : ℝ), ∀ {f : Pt K → ℝ} {w x : K → ℝ}, Measurable f → 0 ≤ f →
    LivesNear 0 1 f → (∀ y, f y ≤ C) → C⁻¹ ≤ deg f → Continuous w → Continuous x → (∀ κ, w κ ∈ Icc 0 4) →
    (∀ κ, ∫ y, f y * w (κ⁻¹ * y.sheet) = deg f * x κ) → ∃ W : Pt K → ℝ, (∀ k, W k ≠ 0 → k.freq ≤ exp (R + 1)) ∧
      IsMeanOf (volume.restrict (strip K R)) volume (fun k => M • right k f) W (fun y => x y.sheet)
        (M * (exp (R + 1) * C)) := by
  have cpt := isCompact_strip (K := K) (R + 1)
  obtain ⟨M, M0, hM⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_ge_atTop (∫ k in strip K (R + 1), 4 * k⁻¹.freq * C))).exists
  refine ⟨M, M0, fun {f w x} mf f0 near le ge cw cx hw e => ?_⟩
  have pos : 0 < deg f := (inv_pos.2 C0).trans_le ge
  set W := (strip K (R + 1)).indicator fun k => w k.sheet * k⁻¹.freq * (deg f)⁻¹ / M with hW
  have freq : ∀ k, W k ≠ 0 → k.freq ≤ exp (R + 1) := fun k h =>
    exp_le_exp.2 (le_of_abs_le (mem_of_indicator_ne_zero h : k ∈ strip K (R + 1)))
  have int : ∀ {g : Pt K → ℝ}, Continuous g → IntegrableOn g (strip K (R + 1)) :=
    fun h => h.continuousOn.integrableOn_compact cpt
  refine ⟨W, freq, ?_, by fun_prop, (int (by fun_prop)).integrable_indicator cpt.measurableSet,
    indicator_nonneg fun k _ => by have := (hw k.sheet).1; positivity, ?_, by positivity, fun k h y => ?_, ?_⟩
  · change Measurable fun z : Pt K × Pt K => M * (z.1.freq * f (z.2 * z.1))
    fun_prop
  · rw [hW, integral_indicator cpt.measurableSet, integral_div, div_le_one M0]
    refine le_trans (integral_mono (int (by fun_prop)) (int (by fun_prop)) fun k => ?_) hM
    have := (hw k.sheet).2
    have := inv_le_of_inv_le₀ C0 ge
    dsimp only; gcongr
  · have : 0 ≤ f (y * k) := f0 _
    change |M * (k.freq * f (y * k))| ≤ _
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exacts [freq k h, le _]
  · refine ae_restrict_of_forall_mem (isCompact_strip R).measurableSet fun y hy => mul_left_cancel₀ pos.ne' ?_
    rw [← e, ← integral_const_mul, ← integral_mul_left_eq_self _ y]
    congr 1 with k
    by_cases z : f (y * k) = 0
    · simp [z]
    have : k ∈ strip K (R + 1) := by
      have := abs_le.1 (near _ z)
      have := abs_le.1 (show |y.u| ≤ R from hy)
      simp only [Pt.mul_u] at *
      exact (abs_le (a := k.u) (b := R + 1)).2 ⟨by linarith, by linarith⟩
    simp [hW, this]
    field_simp

theorem exists_freeAt_near (h : HasFreeBumps G V) (hR : 0 ≤ R) : ∃ C, ∀ ℓ : Entries K →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∀ u, ∀ ε > 0,
    ∃ F, FreeAt G V u C F ∧ IntegrableOn (fun y => |2 + ℓ (entries y.sheet) - F y|) (strip K R) ∧
      ∫ y in strip K R, |2 + ℓ (entries y.sheet) - F y| ≤ ε := by
  obtain ⟨η, η0, kernel⟩ := exists_kernel K
  obtain ⟨C, C0, bumps⟩ := h η η0
  obtain ⟨M, M0, mean⟩ := exists_isMeanOf (K := K) R C0
  refine ⟨M * exp (R + 1) * C, fun ℓ hℓ u ε pos => ?_⟩
  obtain ⟨n, n0, average⟩ := exists_average_near (volume.restrict (strip K R)) (volume : Measure (Pt K))
    (M * (exp (R + 1) * C)) pos
  obtain ⟨f, near, le, ge, small, free : FreeAt G V _ C f⟩ := bumps (u + log ((n : ℝ)⁻¹ * M))
  obtain ⟨w, cw, hw, e⟩ := kernel f free.isDivisor ((inv_pos.2 C0).trans_le ge) small ℓ hℓ
  obtain ⟨g, mg, hg, gf, ae⟩ := exists_measurable free.isDivisor
  have dg : deg g = deg f := integral_congr_ae ae
  have free := free.of_approx gf hg fun ε pos =>
    ⟨f, free, (integral_eq_zero_of_ae (ae.mono fun _ h => by simp [h])).trans_le pos.le⟩
  obtain ⟨W, freq, isMean⟩ := mean (x := fun κ => 2 + ℓ (entries κ)) mg hg.1 (near.of_le hg.1 gf)
    (fun y => (gf y).trans (le y)) (dg ▸ ge) cw (by fun_prop) hw fun κ => by
      rw [dg, ← e]; exact integral_congr_ae (ae.mono fun _ h => by simp only [h])
  obtain ⟨s, hs, int, near⟩ := average isMean
    (fun j s => FreeAt G V u (j * ((n : ℝ)⁻¹ * M * exp (R + 1) * C)) ((n : ℝ)⁻¹ • s)) (by simpa using FreeAt.zero)
    fun j s t hs ht => by
      rw [smul_add, Nat.cast_succ, add_one_mul]
      refine hs.add ?_
      obtain rfl | ⟨k, z, rfl⟩ := ht
      · rw [smul_zero]; exact FreeAt.zero.mono (by positivity)
      · rw [smul_smul]; exact free.smul_right (by positivity) (one_le_exp (by linarith)) (freq k z)
  exact ⟨_, hs.mono (le_of_eq (by field_simp)), int, near⟩

theorem exists_freeBy_coefficient (h : HasFreeBumps G V) (hR : 0 ≤ R) : ∃ C, ∀ ℓ : Entries K →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 →
    ∃ g, Continuous g ∧ FreeBy G V C g ∧ ∀ y, |y.u| ≤ R → g y = 2 + ℓ (entries y.sheet) := by
  obtain ⟨C, near⟩ := exists_freeAt_near h (R := R + 1) (by linarith)
  obtain ⟨χ, test, χ0, -, one, zero⟩ := exists_window hR
  obtain ⟨C', top⟩ := exists_freeBy_base G V (test.smul 3).isSmooth fun u => mul_nonneg zero_le_three (χ0 u)
  refine ⟨max C C', fun ℓ hℓ => ?_⟩
  have bound := fun κ => abs_le.1 ((abs_entries_le ℓ κ).trans hℓ)
  have nonneg : ∀ κ, 0 ≤ 2 + ℓ (entries κ) := fun κ => by linarith [bound κ]
  have cont : Continuous fun y : Pt K => min (2 + ℓ (entries y.sheet)) (3 * χ y.u) := by
    have := test.continuous; fun_prop
  refine ⟨_, cont, fun u => ?_, fun y hy => min_eq_left (by rw [one _ hy]; linarith [bound y.sheet])⟩
  have top := (top u).mono (le_max_right C C')
  refine top.of_approx (fun _ => min_le_right ..) (top.isDivisor.of_le cont.aestronglyMeasurable
    (fun y => le_min (nonneg _) (top.isDivisor.1 y)) fun _ => min_le_right ..) fun ε pos => ?_
  obtain ⟨F, free, int, le⟩ := near ℓ hℓ u ε pos
  refine ⟨_, (free.mono (le_max_left ..)).inf top, le_trans ?_ le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip K (R + 1)) fun y hy => by
    simp [zero y.u (le_of_not_ge hy), nonneg, free.isDivisor.apply_nonneg]]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) int (.of_forall fun y => abs_inf_sub_inf_le_abs ..)

end FontaineMazurTheory.Cover.Free
