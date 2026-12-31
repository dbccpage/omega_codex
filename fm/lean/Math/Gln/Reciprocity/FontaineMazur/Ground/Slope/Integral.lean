import Gln.Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle
open MeasureTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {f g : E.Sub → ℝ} {S' S T' T X U K : E.Sub} {a b c s t ε η : ℝ}

namespace Slope

variable {φ m : ℝ → ℝ}

theorem antitone_of_sub_le_mul (h : ∀ s t, s ≤ t → φ t - φ s ≤ (t - s) * (m s - m t)) : Antitone φ := by
  have key (n : ℕ) : ∀ s t, s ≤ t → φ t - φ s ≤ (1 / 2) ^ n * ((t - s) * (m s - m t)) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro s t le
      linear_combination ih s ((s + t) / 2) (by linarith) + ih ((s + t) / 2) t (by linarith)
  intro s t le
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_const _) (key · s t le)

theorem integral_le_sub (anti : Antitone m) (h : ∀ s t, s ≤ t → (t - s) * m t ≤ φ s - φ t) (le : s ≤ t) :
    ∫ u in s..t, m u ≤ φ s - φ t := by
  have : Antitone fun t => φ t + ∫ u in s..t, m u := antitone_of_sub_le_mul (m := m) fun a b le => by
    have h₁ := intervalIntegral.integral_interval_sub_left (μ := volume) (a := s) (b := b) (c := a)
      anti.intervalIntegrable anti.intervalIntegrable
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) le anti.intervalIntegrable
      (intervalIntegrable_const (c := m a)) fun u hu => anti hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    linarith [h a b le]
  have := this le
  simp only [intervalIntegral.integral_same] at this
  linarith

theorem integral_le_sub' (mono : Monotone m) (h : ∀ s t, s ≤ t → (t - s) * m s ≤ φ t - φ s) (le : s ≤ t) :
    ∫ u in s..t, m u ≤ φ t - φ s := by
  simpa using integral_le_sub (m := fun u => m (-u)) (φ := fun u => φ (-u)) (fun _ _ p => mono (neg_le_neg p))
    (fun a b le => by linarith [h _ _ (neg_le_neg le)]) (neg_le_neg le)

theorem integral_Ioi_le (anti : Antitone m) (m₀ : ∀ t, 0 ≤ m t) (φ₀ : ∀ t, 0 ≤ φ t)
    (h : ∀ s t, s ≤ t → (t - s) * m t ≤ φ s - φ t) (s : ℝ) : IntegrableOn m (Ioi s) ∧ ∫ u in Ioi s, m u ≤ φ s := by
  have le : ∀ᶠ t in atTop, ∫ u in s..t, m u ≤ φ s :=
    (eventually_ge_atTop s).mono fun t le => by linarith [integral_le_sub anti h le, φ₀ t]
  have int : IntegrableOn m (Ioi s) := integrableOn_Ioi_of_intervalIntegral_norm_bounded (φ s) s
    (fun _ => anti.intervalIntegrable.1) tendsto_id (by simpa only [Real.norm_of_nonneg (m₀ _), id] using le)
  exact ⟨int, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi s int tendsto_id) le⟩

theorem integral_Iic_le (mono : Monotone m) (m₀ : ∀ t, 0 ≤ m t) (φ₀ : ∀ t, 0 ≤ φ t)
    (h : ∀ s t, s ≤ t → (t - s) * m s ≤ φ t - φ s) (t : ℝ) : IntegrableOn m (Iic t) ∧ ∫ u in Iic t, m u ≤ φ t := by
  have le : ∀ᶠ s in atBot, ∫ u in s..t, m u ≤ φ t :=
    (eventually_le_atBot t).mono fun s le => by linarith [integral_le_sub' mono h le, φ₀ s]
  have int : IntegrableOn m (Iic t) := integrableOn_Iic_of_intervalIntegral_norm_bounded (φ t) t
    (fun _ => mono.intervalIntegrable.1) tendsto_id (by simpa only [Real.norm_of_nonneg (m₀ _), id] using le)
  exact ⟨int, le_of_tendsto (intervalIntegral_tendsto_integral_Iic t int tendsto_id) le⟩

end Slope

variable (f) [IsDegree f]

theorem integral_relVal_harderNarasimhanStep_left (h : FinLE S' S) (hX : X.FinDeg) (le : S' ≤ X) (t : ℝ) :
    IntegrableOn (fun s => relVal (harderNarasimhanStep f S' S s) X) (Ioi t) ∧
      ∫ s in Ioi t, relVal (harderNarasimhanStep f S' S s) X ≤
        f (harderNarasimhanStep f S' S t) - f (harderNarasimhanStep f S' S t ⊓ X) - t * relVal (harderNarasimhanStep f S' S t) X := by
  refine Slope.integral_Ioi_le (fun _ _ p => relVal_mono (antitone_harderNarasimhanStep p) le_rfl) (fun _ => relVal_nonneg ..)
    (fun t => sub_nonneg.2 ((slopesGE_harderNarasimhanStep f h t).bound (finDeg_harderNarasimhanStep.inf hX) (le_inf (le_harderNarasimhanStep h) le) inf_le_left))
    (fun s t st => ?_) t
  have p : harderNarasimhanStep f S' S t ≤ harderNarasimhanStep f S' S s := antitone_harderNarasimhanStep st
  have h₁ := IsDegree.supermodular f (S := harderNarasimhanStep f S' S t) (T := harderNarasimhanStep f S' S s ⊓ X) (by fin_deg) (by fin_deg)
  have h₂ := val_sup_add_val_inf (harderNarasimhanStep f S' S t) (harderNarasimhanStep f S' S s ⊓ X)
  rw [← inf_assoc, inf_of_le_left p] at h₁ h₂
  rw [relVal]
  linear_combination h₁ + s * h₂ + (slopesGE_harderNarasimhanStep f h s).bound (X := harderNarasimhanStep f S' S t ⊔ harderNarasimhanStep f S' S s ⊓ X)
    (by fin_deg) (le_sup_of_le_left (le_harderNarasimhanStep h)) (sup_le p inf_le_left)

theorem integral_relVal_harderNarasimhanStep_right (h : FinLE S' S) (hX : X.FinDeg) (le : X ≤ S) (t : ℝ) :
    IntegrableOn (fun s => relVal X (harderNarasimhanStep f S' S s)) (Iic t) ∧
      ∫ s in Iic t, relVal X (harderNarasimhanStep f S' S s) ≤
        t * (val (X ⊔ harderNarasimhanStep f S' S t) - val (harderNarasimhanStep f S' S t)) - (f (X ⊔ harderNarasimhanStep f S' S t) - f (harderNarasimhanStep f S' S t)) := by
  refine Slope.integral_Iic_le (fun _ _ p => relVal_mono le_rfl (antitone_harderNarasimhanStep p)) (fun _ => relVal_nonneg ..)
    (fun t => sub_nonneg.2 ((slopesLE_harderNarasimhanStep f h t).bound (hX.sup finDeg_harderNarasimhanStep) le_sup_right (sup_le le harderNarasimhanStep_le)))
    (fun s t st => ?_) t
  have p : harderNarasimhanStep f S' S t ≤ harderNarasimhanStep f S' S s := antitone_harderNarasimhanStep st
  have h₁ := IsDegree.supermodular f (S := X ⊔ harderNarasimhanStep f S' S t) (T := harderNarasimhanStep f S' S s) (by fin_deg) (by fin_deg)
  have h₂ := val_sup_add_val_inf (X ⊔ harderNarasimhanStep f S' S t) (harderNarasimhanStep f S' S s)
  rw [sup_assoc, sup_of_le_right p] at h₁ h₂
  rw [relVal_eq_val_sup_sub]
  linear_combination h₁ + t * h₂ + (slopesLE_harderNarasimhanStep f h t).bound (X := (X ⊔ harderNarasimhanStep f S' S t) ⊓ harderNarasimhanStep f S' S s)
    (by fin_deg) (le_inf le_sup_right p) (inf_le_of_right_le harderNarasimhanStep_le)

theorem deg_add_integral_le (h : FinLE S' S) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) (t : ℝ) :
    f X - f S' - t * (val X - val S') + (∫ s in Ioi t, relVal (harderNarasimhanStep f S' S s) X) +
      (∫ s in Iic t, relVal X (harderNarasimhanStep f S' S s)) ≤ slopeExcess f S' S t := by
  have p := (integral_relVal_harderNarasimhanStep_left f h hX h₁ t).2
  rw [relVal, inf_comm] at p
  rw [slopeExcess_eq_harderNarasimhanStep f h]
  linear_combination p + (integral_relVal_harderNarasimhanStep_right f h hX h₂ t).2 + t * val_sup_add_val_inf X (harderNarasimhanStep f S' S t) +
    IsDegree.supermodular f hX (T := harderNarasimhanStep f S' S t) finDeg_harderNarasimhanStep

theorem integral_relVal_harderNarasimhanStep_le_height [E.IsNeutral] (h : FinLE S' X) :
    ∫ s in Ioi 0, relVal (harderNarasimhanStep Sub.deg S' ⊤ s) X ≤ -X.deg := by
  simpa [(SlopesGE.of_neutral h.2).harderNarasimhanStep_eq le_rfl] using (integral_relVal_harderNarasimhanStep_left Sub.deg (.top h.2) h.3 h.1 0).2

theorem integrableOn_val_harderNarasimhanStep_sub (h : FinLE S' S) (t : ℝ) :
    IntegrableOn (fun s => val (harderNarasimhanStep f S' S s) - val S') (Ioi t) := by
  simpa only [relVal_of_ge (le_harderNarasimhanStep h)] using (integral_relVal_harderNarasimhanStep_left f h h.2 le_rfl t).1

theorem integrableOn_sub_val_harderNarasimhanStep (h : FinLE S' S) (t : ℝ) :
    IntegrableOn (fun s => val S - val (harderNarasimhanStep f S' S s)) (Iic t) := by
  simpa only [relVal_of_ge harderNarasimhanStep_le] using (integral_relVal_harderNarasimhanStep_right f h h.3 le_rfl t).1

theorem slopeExcess_sub_eq_integral (h : FinLE S' S) (le : s ≤ t) :
    slopeExcess f S' S s - slopeExcess f S' S t = ∫ u in s..t, (val (harderNarasimhanStep f S' S u) - val S') := by
  have anti : Antitone fun u => val (harderNarasimhanStep f S' S u) - val S' :=
    fun _ _ p => sub_le_sub_right (val_mono (antitone_harderNarasimhanStep p)) _
  have := Slope.integral_le_sub' (φ := slopeExcess f S' S) anti.neg (fun s t _ => by linarith [val_harderNarasimhanStep_le f h t s]) le
  rw [intervalIntegral.integral_neg] at this
  linarith [Slope.integral_le_sub anti (fun s t _ => val_harderNarasimhanStep_le f h s t) le]

theorem slopeDeficit_sub_eq_integral (h : FinLE S' S) (le : s ≤ t) :
    slopeDeficit f S' S t - slopeDeficit f S' S s = ∫ u in s..t, (val S - val (harderNarasimhanStep f S' S u)) := by
  have mono : Monotone fun u => val S - val (harderNarasimhanStep f S' S u) :=
    fun _ _ p => sub_le_sub_left (val_mono (antitone_harderNarasimhanStep p)) _
  have := Slope.integral_le_sub (φ := slopeDeficit f S' S) mono.neg (fun s t _ => by linarith [le_val_harderNarasimhanStep f h s t]) le
  rw [intervalIntegral.integral_neg] at this
  linarith [Slope.integral_le_sub' mono (fun s t _ => le_val_harderNarasimhanStep f h t s) le]

theorem slopeExcess_eq_integral (h : FinLE S' S) (t : ℝ) :
    slopeExcess f S' S t = ∫ s in Ioi t, (val (harderNarasimhanStep f S' S s) - val S') := by
  rw [← sub_zero (slopeExcess ..)]
  exact tendsto_nhds_unique_of_eventuallyEq ((tendsto_slopeExcess f h).const_sub _)
    (intervalIntegral_tendsto_integral_Ioi t (integrableOn_val_harderNarasimhanStep_sub f h t) tendsto_id)
    ((eventually_ge_atTop t).mono fun _ => slopeExcess_sub_eq_integral f h)

theorem slopeDeficit_eq_integral (h : FinLE S' S) (t : ℝ) :
    slopeDeficit f S' S t = ∫ s in Iic t, (val S - val (harderNarasimhanStep f S' S s)) := by
  rw [← sub_zero (slopeDeficit ..)]
  exact tendsto_nhds_unique_of_eventuallyEq ((tendsto_slopeDeficit f h).const_sub _)
    (intervalIntegral_tendsto_integral_Iic t (integrableOn_sub_val_harderNarasimhanStep f h t) tendsto_id)
    ((eventually_le_atBot t).mono fun _ => slopeDeficit_sub_eq_integral f h)

theorem abs_slopeExcess_sub_le (h : FinLE S' S) (s t : ℝ) :
    |slopeExcess f S' S s - slopeExcess f S' S t| ≤ (val S - val S') * |s - t| := by
  wlog le : s ≤ t
  · simpa only [abs_sub_comm] using this f h t s (le_of_not_ge le)
  rw [abs_of_nonneg (sub_nonneg.2 (antitone_slopeExcess f h le)), abs_of_nonpos (sub_nonpos.2 le)]
  linarith [slopeExcess_le_add_mul f h le]

theorem continuous_slopeExcess (h : FinLE S' S) : Continuous (slopeExcess f S' S) :=
  (LipschitzWith.of_dist_le' (abs_slopeExcess_sub_le f h)).continuous

theorem continuous_slopeDeficit (h : FinLE S' S) : Continuous (slopeDeficit f S' S) := by
  have := continuous_slopeExcess f h
  rw [funext (slopeDeficit_eq f h)]
  fun_prop

end FontaineMazurTheory
