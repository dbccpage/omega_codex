import Gln.Reciprocity.FontaineMazur.Ground.Slope.Integral

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle
open MeasureTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {f g : E.Sub → ℝ} {S' S T' T X U K : E.Sub} {a b c s t ε η : ℝ}

open Classical in
def slopeLaw (f : E.Sub → ℝ) (S' S : E.Sub) : Measure ℝ :=
  if h : ∃ μ : Measure ℝ, μ univ = .ofReal (val S - val S') ∧
    ∀ a, μ (Ici a) = .ofReal (val (harderNarasimhanStep f S' S a) - val S') then h.choose else 0

instance : IsFiniteMeasure (slopeLaw f S' S) := by
  unfold slopeLaw
  split_ifs with h
  · exact ⟨h.choose_spec.1.trans_lt ENNReal.ofReal_lt_top⟩
  · infer_instance

namespace Slope

variable (μ : Measure ℝ) [SFinite μ]

theorem lintegral_sub_right (t : ℝ) : ∫⁻ x, .ofReal (x - t) ∂μ = ∫⁻ s in Ioi t, μ (Ici s) := by
  have m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  refine .trans (lintegral_congr fun x => ?_) ((Measure.prod_apply m).symm.trans (Measure.prod_apply_symm m))
  change _ = volume.restrict (Ioi t) (Iic x)
  simp [Iic_inter_Ioi]

theorem lintegral_sub_left (t : ℝ) : ∫⁻ x, .ofReal (t - x) ∂μ = ∫⁻ s in Iic t, μ (Iio s) := by
  have m : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  refine .trans (lintegral_congr fun x => ?_) ((Measure.prod_apply m).symm.trans (Measure.prod_apply_symm m))
  change _ = volume.restrict (Iic t) (Ioi x)
  simp [Ioi_inter_Iic]

end Slope

variable (f) [IsDegree f] (h : FinLE S' S)

include h

theorem slopeLaw_spec : slopeLaw f S' S univ = .ofReal (val S - val S') ∧
    ∀ a, slopeLaw f S' S (Ici a) = .ofReal (val (harderNarasimhanStep f S' S a) - val S') := by
  let F : StieltjesFunction ℝ :=
    { toFun a := val (harderNarasimhanStep f S' S (-a))
      mono' _ _ p := val_mono (antitone_harderNarasimhanStep (neg_le_neg p))
      right_continuous' a := continuousWithinAt_Ioi_iff_Ici.1 <| (continuous_val.tendsto _).comp <|
        .comp (g := harderNarasimhanStep f S' S) (iInf_harderNarasimhanStep f h (-a) ▸ antitone_harderNarasimhanStep.tendsto_nhdsLT_iInf (-a)) tendsto_neg_nhdsGT }
  have bot : Tendsto F atBot (𝓝 (val S')) :=
    (continuous_val.tendsto _).comp ((tendsto_harderNarasimhanStep_atTop f h).comp tendsto_neg_atBot_atTop)
  have top : Tendsto F atTop (𝓝 (val S)) :=
    (continuous_val.tendsto _).comp ((tendsto_harderNarasimhanStep_atBot f h).comp tendsto_neg_atTop_atBot)
  unfold slopeLaw
  split_ifs with e
  · exact e.choose_spec
  · refine (e ⟨F.measure.neg, by simpa using F.measure_univ bot top, fun a => ?_⟩).elim
    rw [Measure.neg_apply, neg_Ici, F.measure_Iic bot]
    simp [F]

theorem slopeLaw_univ : slopeLaw f S' S univ = .ofReal (val S - val S') := (slopeLaw_spec f h).1

theorem slopeLaw_Ici (a : ℝ) : slopeLaw f S' S (Ici a) = .ofReal (val (harderNarasimhanStep f S' S a) - val S') :=
  (slopeLaw_spec f h).2 a

theorem slopeLaw_Iio (a : ℝ) : slopeLaw f S' S (Iio a) = .ofReal (val S - val (harderNarasimhanStep f S' S a)) := by
  rw [← compl_Ici, measure_compl measurableSet_Ici (measure_ne_top _ _), slopeLaw_univ f h, slopeLaw_Ici f h,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 (val_mono (le_harderNarasimhanStep h))), sub_sub_sub_cancel_right]

theorem slopeLaw_real_univ : (slopeLaw f S' S).real univ = val S - val S' := by
  rw [Measure.real, slopeLaw_univ f h, ENNReal.toReal_ofReal (sub_nonneg.2 (val_mono h.1))]

theorem slopeLaw_real_Ici (a : ℝ) : (slopeLaw f S' S).real (Ici a) = val (harderNarasimhanStep f S' S a) - val S' := by
  rw [Measure.real, slopeLaw_Ici f h, ENNReal.toReal_ofReal (sub_nonneg.2 (val_mono (le_harderNarasimhanStep h)))]

theorem slopeLaw_eq {μ : Measure ℝ} (e : ∀ a, μ (Ici a) = .ofReal (val (harderNarasimhanStep f S' S a) - val S')) :
    slopeLaw f S' S = μ := Measure.ext_of_Ici _ _ fun a => by rw [e, slopeLaw_Ici f h]

theorem slopeLaw_shift [IsDegree g] (e : ∀ X, g X = f X + c * val X) :
    slopeLaw g S' S = (slopeLaw f S' S).map (· + c) := slopeLaw_eq g h fun a => by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici, preimage_add_const_Ici, slopeLaw_Ici f h, harderNarasimhanStep_shift e]

theorem lintegral_sub_right_slopeLaw (t : ℝ) :
    ∫⁻ x, .ofReal (x - t) ∂slopeLaw f S' S = .ofReal (slopeExcess f S' S t) := by
  rw [Slope.lintegral_sub_right, slopeExcess_eq_integral f h, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_val_harderNarasimhanStep_sub f h t) (.of_forall fun _ => sub_nonneg.2 (val_mono (le_harderNarasimhanStep h)))]
  exact lintegral_congr (slopeLaw_Ici f h)

theorem lintegral_sub_left_slopeLaw (t : ℝ) :
    ∫⁻ x, .ofReal (t - x) ∂slopeLaw f S' S = .ofReal (slopeDeficit f S' S t) := by
  rw [Slope.lintegral_sub_left, slopeDeficit_eq_integral f h, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_sub_val_harderNarasimhanStep f h t) (.of_forall fun _ => sub_nonneg.2 (val_mono harderNarasimhanStep_le))]
  exact lintegral_congr (slopeLaw_Iio f h)

theorem integrable_slopeLaw : Integrable (fun x => x) (slopeLaw f S' S) := by
  have p := integrable_toReal_of_lintegral_ne_top (by fun_prop)
    ((lintegral_sub_right_slopeLaw f h 0).trans_ne ENNReal.ofReal_ne_top)
  have q := integrable_toReal_of_lintegral_ne_top (by fun_prop)
    ((lintegral_sub_left_slopeLaw f h 0).trans_ne ENNReal.ofReal_ne_top)
  simpa [Pi.sub_def, ENNReal.toReal_ofReal'] using p.sub q

theorem slopeExcess_eq_integral_slopeLaw (t : ℝ) : slopeExcess f S' S t = ∫ x, max (x - t) 0 ∂slopeLaw f S' S := by
  rw [← ENNReal.toReal_ofReal slopeExcess_nonneg, ← lintegral_sub_right_slopeLaw f h,
    ← integral_toReal (by fun_prop) (by simp)]
  rfl

theorem slopeDeficit_eq_integral_slopeLaw (t : ℝ) : slopeDeficit f S' S t = ∫ x, max (t - x) 0 ∂slopeLaw f S' S := by
  rw [← ENNReal.toReal_ofReal slopeDeficit_nonneg, ← lintegral_sub_left_slopeLaw f h,
    ← integral_toReal (by fun_prop) (by simp)]
  rfl

theorem integral_slopeLaw : ∫ x, x ∂slopeLaw f S' S = f S - f S' := by
  have p := lintegral_sub_right_slopeLaw f h 0
  have q := lintegral_sub_left_slopeLaw f h 0
  simp only [sub_zero, zero_sub] at p q
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_slopeLaw f h), p, q,
    ENNReal.toReal_ofReal slopeExcess_nonneg, ENNReal.toReal_ofReal slopeDeficit_nonneg, slopeDeficit_eq f h]
  ring

theorem slopesLE_iff_ae : SlopesLE f S' S a ↔ ∀ᵐ x ∂slopeLaw f S' S, x ≤ a := by
  refine .trans (b := slopeExcess f S' S a ≤ 0) ⟨(·.slopeExcess_eq.le), slopesLE_of_slopeExcess_nonpos h⟩ ?_
  rw [← ENNReal.ofReal_eq_zero, ← lintegral_sub_right_slopeLaw f h, lintegral_eq_zero_iff (by fun_prop)]
  simp [EventuallyEq]

theorem slopesGE_iff_ae : SlopesGE f S' S a ↔ ∀ᵐ x ∂slopeLaw f S' S, a ≤ x := by
  refine .trans (b := slopeDeficit f S' S a ≤ 0) ⟨(·.slopeDeficit_eq.le), slopesGE_of_slopeDeficit_nonpos h⟩ ?_
  rw [← ENNReal.ofReal_eq_zero, ← lintegral_sub_left_slopeLaw f h, lintegral_eq_zero_iff (by fun_prop)]
  simp [EventuallyEq]

end FontaineMazurTheory
