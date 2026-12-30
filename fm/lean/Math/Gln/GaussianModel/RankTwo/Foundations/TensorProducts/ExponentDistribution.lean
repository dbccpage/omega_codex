import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ElementaryDivisorLaw

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {T : Set Site} {M Y Z : K.Mod ι} {G H : K.Mod κ} {A N : K.Sub ι}
  {R : K.Sub (ι ⊕ ι)} {m s t : ℝ}

@[simp] theorem gens_bot_eq_fibreRank (M : K.Mod ι) : gens M ⊥ = frk M :=
  tendsto_nhds_unique (tendsto_gens M ⊥) <| tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (h : 0 < t) => by
    simp [len_twist_eq_fibreRank M h.le, h.ne']

theorem gens_le_fibreRank (M Y : K.Mod ι) : gens M Y ≤ frk M := by simpa using gens_anti M (bot_le (a := Y))

theorem gens_sup_sub (M Y : K.Mod ι) (A : K.Sub ι) : gens (M ⊔ sub A) Y = gens M (Y ⊔ sub A) :=
  gens_eq_of_len fun t _ => by rw [Hom.map_sup, twist_sub, len_sup_of_le (by order)]; ac_rfl

def expProb (M Y : K.Mod ι) (t : ℝ) : ℝ := (frk M - gens (twist t M) Y) / frk M

theorem expProb_eq_rkLead (M Y : K.Mod ι) (t : ℝ) : expProb M Y t = rkLead M t Y / frk M := rfl

theorem gens_twist_eq (M Y : K.Mod ι) (t : ℝ) : gens (twist t M) Y = frk M * (1 - expProb M Y t) := by
  obtain h | h := eq_or_ne (frk M) 0
  · simpa [h] using (gens_le_fibreRank (twist t M) Y).antisymm (by simp [h])
  · unfold expProb; field_simp; ring

theorem rkLead_eq_expProb (M Y : K.Mod ι) (t : ℝ) : rkLead M t Y = frk M * expProb M Y t := by rw [rkLead, gens_twist_eq]; ring

@[simp] theorem expProb_nonneg (M Y : K.Mod ι) (t : ℝ) : 0 ≤ expProb M Y t := div_nonneg (by simpa using gens_le_fibreRank (twist t M) Y) (by simp)
@[simp] theorem expProb_le_one (M Y : K.Mod ι) (t : ℝ) : expProb M Y t ≤ 1 := div_le_one_of_le₀ (by simp) (by simp)

@[gcongr] theorem expProb_mono (l : Y ≤ Z) (h : s ≤ t) : expProb M Y s ≤ expProb M Z t :=
  div_le_div_of_nonneg_right (sub_le_sub_left ((gens_anti _ l).trans (antitone_gens M Y h)) _) (by simp)

theorem monotone_expProb (M Y : K.Mod ι) : Monotone (expProb M Y) := fun _ _ => expProb_mono le_rfl

@[simp] theorem expProb_move (g) (M Y : K.Mod ι) : expProb (move g M) (move g Y) = expProb M Y := by ext; simp only [expProb, ← move_twist, gens_move, fibreRank_move]
@[simp] theorem expProb_twist_left (M Y : K.Mod ι) (s t : ℝ) : expProb (twist s M) Y t = expProb M Y (t + s) := by simp [expProb]
@[simp] theorem expProb_twist (M Y : K.Mod ι) (s t : ℝ) : expProb M (twist s Y) t = expProb M Y (t - s) := by
  rw [expProb, expProb, ← gens_twist s _ Y, twist_twist, add_sub_cancel]
@[simp] theorem expProb_sup_sub (M Y : K.Mod ι) (A : K.Sub ι) : expProb (M ⊔ sub A) (Y ⊔ sub A) = expProb (M ⊔ sub A) Y := by
  ext; simp [expProb, gens_sup_sub]
@[simp] theorem expProb_bot (M : K.Mod ι) (t : ℝ) : expProb M ⊥ t = 0 := by simp [expProb]

theorem expProb_of_frk_eq_zero (h : frk M = 0) : expProb M Y t = 0 := by simp [expProb, h]
theorem expProb_eq_one (l : twist t M ≤ Y) (n : frk M ≠ 0) : expProb M Y t = 1 := by simp [expProb, gens_of_le l, n]

theorem expProb_ball (Y : K.Mod ι) (t : ℝ) : expProb (ball 0) Y t = rk (lead t Y) / Nat.card ι := by simp [expProb]

theorem expProb_lat_sup_sub (l : A ≤ N) (y : Y ≤ sub N) (t : ℝ) : expProb (lat N ⊔ sub A) Y t = (rk (lead t (Y ⊔ sub A)) - rk A) / (rk N - rk A) := by
  rw [expProb, Hom.map_sup, twist_sub, gens_sup_sub, ← gens_twist (-t), twist_twist, neg_add_cancel, twist_zero, gens_lat,
    inf_of_le_left (by simp [l, y]), lat_sup_sub, excess_of_ge₂ l, lead]; ring

theorem expProb_lat (y : Y ≤ sub N) (t : ℝ) : expProb (lat N) Y t = rk (lead t Y) / rk N := by simpa [rk_bot] using expProb_lat_sup_sub bot_le y t

protected theorem PreservesProductLengths.frk (r : PreservesProductLengths T R M) : frk M = rk (R.map .fst) := by
  rw [eq_len, r.len_twist 1 .rfl (by rw [← r.image]; sites [r.on]), r.preimage, len_lat_ball _ zero_le_one, one_mul]

protected theorem PreservesProductLengths.expProb (r : PreservesProductLengths T R M) (Y : K.Mod ι) : expProb M Y = fun t => rk (lead t ((sub R).relPreimage Y)) / frk M := by
  ext; rw [expProb, gens_relImage r.image, r.frk, sub_sub_cancel]

theorem PreservesProductLengths.rk_lead (r : PreservesProductLengths T R M) (Y : K.Mod ι) (t : ℝ) : rk (lead t ((sub R).relPreimage Y)) = frk M * expProb M Y t := by
  linarith [gens_relImage r.image Y t, gens_twist_eq M Y t, r.frk]

theorem PreservesProductLengths.le_ball (r : PreservesProductLengths T R M) (l : Y ≤ twist s M) : (sub R).relPreimage Y ≤ ball s := by
  grw [l]; simpa using (twist s).mono (r.preimage.trans_le (lat_le_ball _))

theorem continuousWithinAt_expProb (M Y : K.Mod ι) (t : ℝ) : ContinuousWithinAt (expProb M Y) (.Ici t) t := by
  obtain ⟨R, r⟩ := exists_preservesProductLengths M Set.countable_empty (by simp)
  rw [r.expProb, ← continuousWithinAt_Ioi_iff_Ici]; exact (tendsto_rk_lead _ t).div_const _

theorem expProb_eq_zero (l : Y ≤ twist s M) (h : t < s) : expProb M Y t = 0 := by
  obtain ⟨R, r⟩ := exists_preservesProductLengths M Set.countable_empty (by simp)
  simp [r.expProb, lead_eq_bot (r.le_ball l) h]

theorem len_twist_eq_intervalIntegral (l : Y ≤ twist s M) (h : s ≤ m) : len Y (twist m M) = frk M * ∫ t in s..m, expProb M Y t := by
  obtain ⟨R, r⟩ := exists_preservesProductLengths M Set.countable_empty (by simp)
  simp [r.len_twist (Y := Y) m (by within) (by simp), len_ball_eq_integral (r.le_ball l) h, r.rk_lead]

theorem hasDerivWithinAt_len_twist (M Y : K.Mod ι) (t : ℝ) (w : Y ≲ M := by within) :
    HasDerivWithinAt (fun m => len Y (twist m M)) (frk M * expProb M Y t) (.Ioi t) t := by
  obtain ⟨R, r⟩ := exists_preservesProductLengths M Set.countable_empty (by simp)
  simpa only [r.len_twist _ w (by simp), r.rk_lead] using hasDerivWithinAt_len_ball ((sub R).relPreimage Y) t (by within [r.preimage])

theorem expProb_eq_of_len (e : ∀ m, len Y (twist m M) = len G (twist m H)) (t : ℝ) (w : Y ≲ M := by within) (w' : G ≲ H := by within) :
    frk M * expProb M Y t = frk H * expProb H G t :=
  (uniqueDiffWithinAt_Ioi t).eq_deriv _ (hasDerivWithinAt_len_twist M Y t) (by simpa only [e] using hasDerivWithinAt_len_twist H G t)

@[simp] theorem expProb_reindex (e : ι ≃ κ) (M Y : K.Mod ι) : expProb (M.reindex e) (Y.reindex e) = expProb M Y := by
  ext t; rw [expProb, expProb, fibreRank_reindex]; congr 2
  exact gens_eq_of_len fun s _ => by simp only [Lax.map_reindex, ← reindex_sup]; exact len_reindex e _ _

theorem expProb_sup_twist (M Y : K.Mod ι) (h : t < s) : expProb M (Y ⊔ twist s M) t = expProb M Y t := by
  unfold expProb; congr 2
  refine tendsto_nhds_unique (tendsto_gens ..) ((tendsto_gens ..).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with u m
  rw [sup_assoc, twist_twist, sup_of_le_right (antitone_twist M (by linarith [m.2]))]

def expLaw (M Y : K.Mod ι) : Measure ℝ := StieltjesFunction.measure ⟨expProb M Y, monotone_expProb M Y, continuousWithinAt_expProb M Y⟩

instance : IsFiniteMeasure (expLaw M Y) :=
  StieltjesFunction.isFiniteMeasure_of_forall_abs_le _ (C := 1) fun t => (abs_of_nonneg (expProb_nonneg M Y t)).trans_le (by simp)

theorem expLaw_congr (h : expProb M Y = expProb H G) : expLaw M Y = expLaw H G := by simp only [expLaw, h]

@[simp] theorem expLaw_move (g) (M Y : K.Mod ι) : expLaw (move g M) (move g Y) = expLaw M Y := expLaw_congr (by simp)
@[simp] theorem expLaw_reindex (e : ι ≃ κ) (M Y : K.Mod ι) : expLaw (M.reindex e) (Y.reindex e) = expLaw M Y := expLaw_congr (by simp)
@[simp] theorem expLaw_sup_sub (M Y : K.Mod ι) (A : K.Sub ι) : expLaw (M ⊔ sub A) (Y ⊔ sub A) = expLaw (M ⊔ sub A) Y := expLaw_congr (by simp)

theorem expLaw_Iic (M Y : K.Mod ι) (t : ℝ) (w : Y ≲ M := by within) : (expLaw M Y).real (.Iic t) = expProb M Y t := by
  obtain ⟨s, l⟩ := w
  rw [Measure.real, expLaw, StieltjesFunction.measure_Iic (l := 0)]
  · simp
  · exact tendsto_const_nhds.congr' ((eventually_lt_atBot (-s)).mono fun _ h => (expProb_eq_zero (twist_le_iff.1 l) h).symm)

theorem expLaw_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ t, expProb M Y t = μ.real (.Iic t)) (w : Y ≲ M := by within) : expLaw M Y = μ :=
  Measure.ext_of_Iic _ _ fun t => (measureReal_eq_measureReal_iff).1 (by rw [expLaw_Iic M Y t, h])

theorem expLaw_of_frk_eq_zero (h : frk M = 0) (w : Y ≲ M := by within) : expLaw M Y = 0 := expLaw_eq (by simp [expProb_of_frk_eq_zero h])

theorem expLaw_twist (M Y : K.Mod ι) (s : ℝ) (w : Y ≲ M := by within) : expLaw M (twist s Y) = (expLaw M Y).map (· + s) :=
  expLaw_eq fun t => by rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]; simp [expLaw_Iic M Y _ w]

theorem expLaw_twist_self (n : frk M ≠ 0) (s : ℝ) : expLaw M (twist s M) = .dirac s := expLaw_eq fun t => by
  obtain h | h := lt_or_ge t s
  · rw [expProb_eq_zero le_rfl h]; simp [Measure.real, h]
  · rw [expProb_eq_one (antitone_twist M h) n]; simp [Measure.real, h]

theorem expLaw_self (n : frk M ≠ 0) : expLaw M M = .dirac 0 := by simpa using expLaw_twist_self n 0

theorem ae_le_exponent (l : Y ≤ twist s M) : ∀ᵐ e ∂expLaw M Y, s ≤ e := by
  have (q : ℚ) : ∀ᵐ e ∂expLaw M Y, q < s → (q : ℝ) ≤ e := eventually_imp_distrib_left.2 fun h =>
    measure_mono_null (t := Set.Iic (q : ℝ)) (fun x n => le_of_not_ge (a := (q : ℝ)) (b := x) n) ((measureReal_eq_zero_iff).1 ((expLaw_Iic M Y q).trans (expProb_eq_zero l h)))
  exact (ae_all_iff.2 this).mono fun _ => le_of_forall_rat_lt_imp_le

theorem ae_exponent_le (l : twist s M ≤ Y) : ∀ᵐ e ∂expLaw M Y, e ≤ s := by
  have : expLaw M Y (.Ioi s) = 0 := by
    rw [expLaw, StieltjesFunction.measure_Ioi (l := expProb M Y s)]
    · simp
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun t h => by simp [expProb, gens_of_le l, gens_of_le ((antitone_twist M h).trans l)])
  simpa [ae_iff, Set.Ioi] using this

theorem isProbabilityMeasure_expLaw (n : frk M ≠ 0) (w : Y ≲ M := by within) (w' : M ≲ Y := by within) : IsProbabilityMeasure (expLaw M Y) := by
  obtain ⟨s, l⟩ := w'
  rw [isProbabilityMeasure_iff_real, ← expProb_eq_one l n, ← expLaw_Iic M Y s]
  exact measureReal_congr (eventuallyEqSet_univ.2 (ae_exponent_le l)).symm

theorem integrable_expLaw (M Y : K.Mod ι) {f : ℝ → ℝ} (c : Continuous f := by fun_prop) (w : Y ≲ M := by within) (w' : M ≲ Y := by within) :
    Integrable f (expLaw M Y) := by
  obtain ⟨s, l⟩ := w
  obtain ⟨t, l'⟩ := w'
  rw [← Measure.restrict_eq_self_of_ae_mem (s := .Icc (-s) t) ((ae_le_exponent (twist_le_iff.1 l)).and (ae_exponent_le l'))]
  exact c.integrableOn_Icc

theorem relLaw_eq_expLaw (M Y : K.Mod ι) (w : Y ≲ M := by within) : relLaw M Y = ENNReal.ofReal (frk M) • expLaw M Y :=
  Measure.ext_of_Iic _ _ fun t => by rw [relLaw_Iic M Y t, rkLead_eq_expProb, ← expLaw_Iic M Y t]; simp [ENNReal.ofReal_mul]

theorem len_twist_eq_mean (M Y : K.Mod ι) (m : ℝ) (w : Y ≲ M := by within) : len Y (twist m M) = frk M * ∫ e, max (m - e) 0 ∂expLaw M Y := by
  simp [len_twist_right_eq_law m M Y, relLaw_eq_expLaw M Y]

theorem twist_len_eq_mean (M Y : K.Mod ι) (m : ℝ) (w : M ≋ Y := by within) : len (twist m M) Y = frk M * ∫ e, max (e - m) 0 ∂expLaw M Y := by
  simp [len_twist_left_eq_law m M Y, relLaw_eq_expLaw M Y]

theorem vol_eq_mean (M Y : K.Mod ι) (w : M ≋ Y := by within) : vol M Y = frk M * ∫ e, e ∂expLaw M Y := by simp [vol_eq_law M Y, relLaw_eq_expLaw M Y]

theorem len_eq_mean (l : Y ≤ M) (w : M ≲ Y := by within) : len M Y = frk M * ∫ e, e ∂expLaw M Y := by
  rw [← vol_of_ge l, vol_eq_mean M Y]

end RankTwoForms.ValuedField
