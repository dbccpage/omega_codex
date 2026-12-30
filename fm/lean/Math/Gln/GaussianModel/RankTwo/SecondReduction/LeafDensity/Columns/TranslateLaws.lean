import Gln.GaussianModel.RankTwo.Lattices.RandomPoints
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open Lattices Filter Topology MeasureTheory Set Metric
open scoped ENNReal

variable {R : ℝ} {g : G}

theorem boxLaw_le (p : 0 < R) : boxLaw 0 R 1 ≤ ENNReal.ofReal (ballVol * R ^ (2 * fldDeg))⁻¹ • volume := by
  have := ballVol_pos
  rw [boxLaw, ProbabilityTheory.cond, volume_box p, one_pow, mul_one, ENNReal.ofReal_inv_of_pos (by positivity)]
  exact fun _ => mul_le_mul_right (Measure.restrict_le_self _) _

theorem eventually_large {ε : ℝ} (e : 0 < ε) : ∀ᶠ R in atTop, boxLaw 0 R 1 {g | 6 * angleSize * R < size g} ≤ .ofReal ε := by
  obtain ⟨η, o, l⟩ := exists_pos_mul_lt e axesConst
  filter_upwards [eventually_ge_atTop 1, (tendsto_id.const_mul_atTop o).eventually_ge_atTop 1] with R r big
  have := isProbability_box (c := 0) (one_pos.trans_le r) one_pos
  grw [← l, ← boxLaw_axes (c := 0) (W := 1) (one_pos.trans_le r) o, ofReal_measureReal]
  refine measure_mono_ae ((ProbabilityTheory.ae_cond_mem measurableSet_box).mono fun g m h => by_contra fun n => not_le.2 (mem_ofPred.1 h) ?_)
  simp only [mem_ofPred] at n
  push Not at n
  simpa using size_le_of_box r le_rfl m fun v => big.trans ((n 0 v).le.trans (le_markAt (mark g) 0 v))

theorem angle_mul_le (g : G) (v) : ‖(auxMu * angle g).1 v‖ * markAt (mark g) v ≤ 2 * markAt (mark (g * quarter)) v := by
  have p := (unimodular_iff.1 (mark_ne_zero g)).1 v
  have a i : ‖(g i 0).1 v‖ ≤ markAt (mark (g * quarter)) v := (le_markAt _ i v).trans_eq' (by rw [mark, mul_entry]; simp)
  have b i := (le_markAt _ i v).trans (markAt_coMark (mark g) v)
  simp only [mu_mul_angle, Prod.fst_sub, Prod.fst_mul, ArchOf.sub_apply, ArchOf.mul_apply]
  grw [norm_sub_le, norm_mul, norm_mul, b, b, a, a]
  exact le_of_eq (by field)

theorem exists_turns : ∃ T : Finset G, ∀ g, ∃ q ∈ T, ‖auxMu * angle (g * q)‖ ≤ 2 ∧ ∀ v, markAt (mark (g * q)) v ≤ size g := by
  classical
  let χ (S : Set (NumberField.InfinitePlace Fld)) : Adele := (.ofReal (S.indicator 1), 0)
  have k (S) : ∃ q : G, q.1 = !![1 - χ S, -χ S; χ S, 1 - χ S] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; ext v; exacts [by by_cases h : v ∈ S <;> simp [χ, h], by simp [χ]]⟩, rfl⟩
  choose q e using k
  refine ⟨Finset.univ.image q, fun g => ?_⟩
  obtain ⟨S, s⟩ : ∃ S : Set _, ∀ v, v ∈ S ↔ markAt (mark g) v < markAt (g · 0) v := ⟨{v | _}, fun _ => .rfl⟩
  have k (v) : markAt (mark (g * q S * quarter)) v ≤ markAt (mark (g * q S)) v ∧ markAt (mark (g * q S)) v ≤ size g := by
    have l (i j) := (Adele.norm_apply_le _ v).trans (abs_le_size g i j)
    have := s v
    simp only [markAt, mark, mul_entry, e] at this ⊢
    by_cases h : v ∈ S <;> simp [χ, h, l] <;> grind
  refine ⟨q S, by simp, (Adele.norm_le_iff one_le_two).2 fun v => le_of_mul_le_mul_right ?_ ((mark_ne_zero (g * q S)).markAt_pos v), fun v => (k v).2⟩
  grw [angle_mul_le, (k v).1]

theorem volume_ball_le : ∃ C > 0, ∀ T > 0, volume {g : G | size g ≤ T} ≤ .ofReal (C * T ^ (2 * fldDeg)) := by
  obtain ⟨S, h⟩ := exists_turns
  let B := closedBall (0 : Adele) (‖Leg.mu⁻¹.val‖ * 2)
  have := ballVol_pos
  refine ⟨S.card * (ballVol * volume.real B) + 1, by positivity, fun T p => ?_⟩
  have : {g : G | size g ≤ T} ⊆ ⋃ q ∈ S, (· * q) ⁻¹' ((fun g => (mark g, angle g)) ⁻¹' markBall 0 T ×ˢ B) := fun g l => by
    obtain ⟨q, m, a, b⟩ := h g
    refine mem_biUnion m ⟨⟨mark_ne_zero _, fun v => by simpa using (b v).trans l⟩, mem_closedBall_zero_iff.2 ?_⟩
    grw [← a, ← norm_mul_le, mu_mul_angle]; rfl
  grw [measure_mono this, measure_biUnion_finset_le]
  simp only [measure_preimage_mul_right, Finset.sum_const]
  grw [preserving_mark.measure_preimage (measurableSet_markBall.prod measurableSet_closedBall).nullMeasurableSet, Measure.prod_prod, markVol, Measure.restrict_le_self _,
    volume_markBall p.le, ← ofReal_measureReal measure_closedBall_lt_top.ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_nsmul]
  exact ENNReal.ofReal_le_ofReal (by rw [nsmul_eq_mul]; linarith [pow_pos p (2 * fldDeg)])

theorem lintegral_ball_le : ∃ C > 0, ∀ (e : G → ℝ≥0∞) δ, Measurable e → (∀ g, ∫⁻ θ in Adele.cell 1, e (g * slide θ) ≤ δ) → ∀ T > 0,
    ∫⁻ g in {g | size g ≤ T}, e g ≤ δ * .ofReal (C * T ^ (2 * fldDeg)) := by
  obtain ⟨C, c, k⟩ := volume_ball_le
  have := angleSize_pos
  refine ⟨C * (2 + angleSize) ^ (2 * fldDeg), by positivity, fun e δ m h T p => ?_⟩
  calc _ = ∫⁻ _ in Adele.cell 1, ∫⁻ g in {g | size g ≤ T}, e g := by simp
    _ ≤ ∫⁻ θ in Adele.cell 1, ∫⁻ g in {g | size g ≤ T * (2 + angleSize)}, e (g * slide θ) := setLIntegral_mono' Adele.measurableSet_cell fun θ c => by
      rw [← (measurePreserving_mul_right volume (slide θ)).setLIntegral_comp_preimage (measurableSet_le (by fun_prop) (by fun_prop)) m]
      refine lintegral_mono_set fun g (l : size _ ≤ T) => ?_
      grw [mem_ofPred, ← mul_inv_cancel_right g (slide θ), size_mul_le, size_inv, show size (slide θ) = _ from size_lower _, l, norm_mu_mul_le le_rfl c, mul_one]
    _ ≤ _ := by
      grw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)), lintegral_mono h, setLIntegral_const, k _ (by positivity)]
      exact le_of_eq (by congr 2; rw [mul_pow]; ring)

theorem integral_mul_le (γ : G) : ∃ C > 0, ∀ (e : G → ℝ), ∀ δ > 0, Measurable e → Bdd e → 0 ≤ e → (∀ g, ∫ θ in Adele.cell 1, e (g * slide θ) ≤ δ) →
    ∀ᶠ R in atTop, ∫ g, e (g * γ) ∂boxLaw 0 R 1 ≤ C * δ := by
  obtain ⟨C, c, k⟩ := lintegral_ball_le
  have := angleSize_pos; have := ballVol_pos; have := size_pos γ
  refine ⟨C * (6 * angleSize * size γ) ^ (2 * fldDeg) / ballVol + 1, by positivity, fun e δ d m b n h => ?_⟩
  replace k := k (fun g => .ofReal (e g)) (.ofReal δ) (by fun_prop) fun g => by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ => e (g * slide θ)) ((b.comp _).integrable (Measurable.aestronglyMeasurable (by fun_prop)))
      (.of_forall fun _ => n _)]
    exact ENNReal.ofReal_le_ofReal (h g)
  obtain ⟨M, b⟩ := b
  obtain ⟨ε, o, small⟩ := exists_pos_mul_lt d M
  filter_upwards [eventually_gt_atTop 0, eventually_large o] with R p l
  have s : MeasurableSet {g : G | size g ≤ 6 * angleSize * R * size γ} := measurableSet_le (by fun_prop) (by fun_prop)
  have s' : MeasurableSet {g : G | 6 * angleSize * R < size g} := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun g => e (g * γ)) (.of_forall fun g => n (g * γ)) (Measurable.aestronglyMeasurable (by fun_prop)),
    ← lintegral_add_compl _ s']
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [add_one_mul, ENNReal.ofReal_add (by positivity) d.le, add_comm]
  refine add_le_add ?_ ((lintegral_mono fun g => ENNReal.ofReal_le_ofReal (le_of_abs_le (b _))).trans
    (by grw [setLIntegral_const, l, ← ENNReal.ofReal_mul' o.le, small]))
  refine (lintegral_mono' (Measure.restrict_mono (s' := (· * γ) ⁻¹' {g | size g ≤ 6 * angleSize * R * size γ})
    (fun g l => (size_mul_le ..).trans (mul_le_mul_of_nonneg_right (not_lt.1 l) this.le)) (boxLaw_le p)) le_rfl).trans ?_
  grw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    (measurePreserving_mul_right volume γ).setLIntegral_comp_preimage s (f := fun g => .ofReal (e g)) (by fun_prop), k _ (by positivity),
    ← ENNReal.ofReal_mul d.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [mul_pow]; field_simp))

end RankTwoForms.Integers.Dense.Columns
