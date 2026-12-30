import Gln.Reciprocity.FontaineMazur.Heights.Profiles

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open MeasureTheory

structure HasDeg (f : ℝ → ℝ) (d : ℝ) : Prop where
  integrable : IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0)
  eq : deg f = d

variable {f g : ℝ → ℝ} {d d' n lo hi r s t : ℝ} {α β A B : DigitProfile} {a c : ℝ → ℕ} {K m : ℕ}

theorem HasDeg.add (h : HasDeg f d) (h' : HasDeg g d') : HasDeg (fun μ => f μ + g μ) (d + d') := by
  constructor <;> simp only [deg, add_div, ← h.eq, ← h'.eq]
  exacts [h.1.add h'.1, integral_add h.1 h'.1]

theorem HasDeg.const_mul (h : HasDeg f d) (t : ℝ) : HasDeg (fun μ => t * f μ) (t * d) := by
  constructor <;> simp only [deg, mul_div_assoc, ← h.eq]
  exacts [h.1.const_mul t, integral_const_mul ..]

theorem HasDeg.sum {f : ι → ℝ → ℝ} {d : ι → ℝ} (h : ∀ i, HasDeg (f i) (d i)) :
    HasDeg (fun μ => ∑ i, f i μ) (∑ i, d i) := by
  constructor <;> simp only [deg, sum_div, ← (h _).eq]
  exacts [integrable_finsetSum _ fun i _ => (h i).1, integral_finsetSum _ fun i _ => (h i).1]

theorem HasDeg.le (h : HasDeg f d) (h' : HasDeg g d') (le : ∀ μ > 0, f μ ≤ g μ) : d ≤ d' :=
  h.eq ▸ h'.eq ▸ setIntegral_mono_on h.1 h'.1 measurableSet_Ioi fun μ pos => div_le_div_of_nonneg_right (le μ pos) pos.le

theorem hasDeg_gap (pos : 0 < r) : HasDeg (gap r) (r * Real.log 2) :=
  ⟨.of_integral_ne_zero ((deg_gap pos).trans_ne (by positivity)), deg_gap pos⟩

theorem hasDeg_low (pos : 0 < lo) : HasDeg (fun μ => if lo < μ then 0 else μ) lo := by
  suffices deg _ = lo from ⟨.of_integral_ne_zero (this.trans_ne pos.ne'), this⟩
  rw [deg, setIntegral_congr_fun (g := (Set.Iic lo).indicator 1) measurableSet_Ioi fun μ (h : 0 < μ) => by
    obtain lt | le := lt_or_ge lo μ <;> simp [*, h.ne', not_lt_of_ge]]
  simp [integral_indicator_one, Set.Iic_inter_Ioi, pos.le]

theorem hasDeg_column (pos : 0 < lo) (h : α.IsSupportedIn m lo hi) :
    HasDeg (fun μ => ∑ j ∈ range m, (α j μ : ℝ)) (logMass α) := by
  refine ⟨?_, (logMass_eq_deg pos h).symm⟩
  obtain ⟨s, le⟩ := exists_le_smul_one fun _ : Unit => α
  simp only [sum_div]
  refine integrable_finsetSum _ fun j _ => Integrable.integrableOn ?_
  rw [← integrableOn_iff_integrable_of_support_subset (s := Set.Ioc lo hi) fun μ ne => (h (i := j) (by simp_all)).2]
  refine .of_bound measure_Ioc_lt_top (Measurable.aestronglyMeasurable (by fun_prop)) (s / lo)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun μ mem => ?_)
  rw [norm_div, NNReal.norm_eq, Real.norm_of_nonneg (pos.trans mem.1).le]
  gcongr
  exacts [by simpa using le () j μ, mem.1.le]

theorem logInner_le_masses (hA : A.IsCompactlySupported) (hB : B.IsCompactlySupported)
    (le : ∀ j μ, (α j μ * β j μ : ℝ) ≤ s * A j μ + t * B j μ) : logInner α β ≤ s * logMass A + t * logMass B := by
  simp only [logMass, ← integral_const_mul]
  rw [← integral_add (hA.integrable.const_mul s) (hB.integrable.const_mul t)]
  exact integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((hA.integrable.const_mul s).add (hB.integrable.const_mul t)) (.of_forall fun _ => le ..)

theorem masses_le_logInner (hA : A.IsCompactlySupported) (hB : B.IsCompactlySupported) (hα : α.IsCompactlySupported)
    (le : ∀ j μ, s * A j μ + t * B j μ ≤ (α j μ * β j μ : ℝ)) : s * logMass A + t * logMass B ≤ logInner α β := by
  simp only [logMass, ← integral_const_mul]
  rw [← integral_add (hA.integrable.const_mul s) (hB.integrable.const_mul t)]
  exact integral_mono ((hA.integrable.const_mul s).add (hB.integrable.const_mul t)) (hα.integrable_mul β) fun _ => le ..

theorem sum_fin_quadratic (K : ℕ) (p q u : ℝ) : ∑ l : Fin (K + 1), (p + q * l.1 + u * l.1 ^ 2) =
    (K + 1) * (p + q * K / 2 + u * K * (2 * K + 1) / 6) := by
  induction K with
  | zero => simp
  | succ K ih => simp only [Fin.sum_univ_castSucc (n := K + 1), Fin.val_castSucc, ih, Fin.val_last]; push_cast; ring

theorem coe_digits (h : Measurable a) (j μ) : (digits a j μ : ℝ) = if j < a μ then 1 else 0 := by
  rw [digits_apply h]; split_ifs <;> rfl

theorem coe_flag (hK : 0 < K) (k j μ) : (flag K α β k j μ : ℝ) = (1 - k.1 / K) * β j μ + k.1 / K * α j μ := by
  show ((((K - k.1 : ℕ) : ℝ≥0) / K * β j μ + (k.1 : ℝ≥0) / K * α j μ : ℝ≥0) : ℝ) = _
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  rw [Nat.cast_sub k.is_le, sub_div, div_self (by positivity)]

theorem exists_common_profile (pos : 0 < r) (hK : 0 < K) (ha : Measurable a) (hc : Measurable c)
    (compact : (digits (a + c)).IsCompactlySupported) : ∃ b : DigitProfile,
    (∀ j μ, (b j μ : ℝ) ≤ gain r K a c K j μ ∧ 4 * digits a j μ ≤ (b j μ : ℝ) ∧
      (b j μ : ℝ) ≤ 2 * digits a j μ + 2 * digits (a + c) j μ) ∧
    2 * logMass (digits a) + 2 * logMass (digits (a + c)) ≤ logMass b + K := by
  have g0 (μ) : 0 ≤ gap r μ / r := div_nonneg (gap_nonneg ..) pos.le
  have g1 (μ) : gap r μ / r ≤ 1 := div_le_one_of_le₀ (gap_le pos μ) pos.le
  have hac : Measurable (a + c) := ha.add hc
  have hg : Measurable (gap r) := (continuous_gap.comp (.prodMk_right r)).measurable
  obtain ⟨b, hb⟩ : ∃ b : DigitProfile, ∀ j μ, (b j μ : ℝ) = if j < a μ then 4 else if j + K < a μ + c μ then 2 else
      if j < a μ + c μ then 2 - gap r μ / r else 0 := by
    refine ⟨_, profile_apply (C := 4) (fun j => ?_) (fun j μ => ?_) (fun μ => ?_) fun j μ => ?_⟩
    · exact .ite (ha measurableSet_Ioi) measurable_const (.ite (hac measurableSet_Ioi) measurable_const
        (.ite (hac measurableSet_Ioi) (by fun_prop) measurable_const))
    all_goals split_ifs <;> first | omega | linarith [g0 μ, g1 μ]
  refine ⟨b, fun j μ => ⟨?_, ?_⟩, ?_⟩
  · rw [hb, gain, descentCoefficient, Nat.sub_eq_zero_of_le (Nat.le_add_right ..)]
    split_ifs <;> try first | omega | exact le_rfl
    · simp [show K + (j - a μ) + 1 - c μ = 0 by omega]
    · have := gap_nonneg r μ
      grw [show K + (j - a μ) + 1 - c μ ≤ K by omega]
      exact le_of_eq (by push_cast; field_simp; ring)
  · rw [hb, coe_digits ha, coe_digits hac, Pi.add_apply]
    split_ifs <;> first | omega | (constructor <;> linarith [g0 μ, g1 μ])
  obtain ⟨m, lo, low, hi, inside⟩ := compact
  have inside' : b.IsSupportedIn m lo hi := fun j μ ne => inside <| (digits_ne_zero hac).2 <| by
    rw [← NNReal.coe_ne_zero, hb] at ne
    grind [Pi.add_apply]
  refine ((((hasDeg_column low (inside.of_le (digits_mono ha hac le_self_add))).const_mul 2).add
    ((hasDeg_column low inside).const_mul 2)).le
    ((hasDeg_column low inside').add ((hasDeg_gap pos).const_mul (K / r))) fun μ _ => ?_).trans ?_
  · calc _ ≤ ∑ j ∈ range m, (b j μ + if j ∈ Ico (a μ + c μ - K) (a μ + c μ) then gap r μ / r else 0) := by
          simp only [mul_sum, ← sum_add_distrib, hb, coe_digits ha, coe_digits hac, Pi.add_apply, mem_Ico]
          exact sum_le_sum fun j _ => by split_ifs <;> first | omega | linarith [g0 μ]
      _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
          gcongr
          exacts [g0 μ, (card_le_card inter_subset_right).trans (by simp; omega)]
  · rw [← mul_assoc, div_mul_cancel₀ _ pos.ne']
    gcongr
    exact mul_le_of_le_one_right K.cast_nonneg (by linarith [Real.log_two_lt_d9])

theorem IsCount.forward_inside (ha : IsCount n lo hi a) (pos : 0 < r) (le : 2 * r ≤ hi) (l : ℕ) :
    (forward r K lo a l).IsSupportedIn (⌊n⌋₊ + K) lo hi := fun j μ ne => by
  rw [← NNReal.coe_ne_zero, forward_apply pos ha.measurable] at ne
  have := Nat.le_floor (ha.le μ)
  split_ifs at ne with h h'
  · exact ⟨by omega, ha.support μ (by omega)⟩
  · rw [mul_ne_zero_iff, div_ne_zero_iff, Nat.cast_ne_zero] at ne
    exact ⟨by omega, h', (gap_support pos ne.1.1).2.trans le⟩
  · exact (ne rfl).elim

theorem IsCount.backward_inside (ha : IsCount n lo hi a) (pos : 0 < r) (l : Fin (K + 1)) :
    (backward r K a l).IsSupportedIn ⌊n⌋₊ lo hi := fun j μ ne => by
  rw [← NNReal.coe_ne_zero, backward_apply pos ha.measurable l.is_le] at ne
  exact ha.isSupportedIn ((digits_ne_zero ha.measurable).2 (ite_ne_right_iff.1 ne).1)

theorem IsCount.hasDeg (ha : IsCount n lo hi a) (low : 0 < lo) : HasDeg (a ·) (logMass (digits a)) := by
  convert hasDeg_column low ha.isSupportedIn with μ
  obtain ⟨k, eq⟩ := exists_add_of_le (Nat.le_floor (ha.le μ))
  simp only [eq, sum_range_add, coe_digits ha.measurable]
  rw [sum_ite_of_true (by simp)]
  simp

theorem le_mass_forward (ha : IsCount n lo hi a) (low : 0 < lo) (pos : 0 < r) (le : 2 * r ≤ hi) (hK : 0 < K) :
    (K + 1) * logMass (digits a) + K * (K + 1) / (12 * r) * (r * Real.log 2) ≤
      profileMass (fun l : Fin (K + 1) => forward r K lo a l) + K * (K + 1) / (12 * r) * lo := by
  refine (((ha.hasDeg low).const_mul _).add ((hasDeg_gap pos).const_mul _)).le
    ((HasDeg.sum fun l : Fin (K + 1) => hasDeg_column low (ha.forward_inside (K := K) pos le l)).add
      ((hasDeg_low low).const_mul _)) fun μ hμ => ?_
  obtain ⟨k, eq⟩ := exists_add_of_le (Nat.le_floor (ha.le μ))
  have tri (p m : ℕ) (le : p ≤ m) : (p : ℝ) ^ 2 / 2 ≤ ∑ j ∈ range m, ((p - j : ℕ) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
    clear le
    induction p with
    | zero => simp
    | succ p ih => simp only [← add_assoc, sum_range_succ', Nat.add_sub_add_right, Nat.sub_zero, Nat.cast_succ]; linarith
  have col (l : Fin (K + 1)) : ∑ j ∈ range (⌊n⌋₊ + K), (forward r K lo a l j μ : ℝ) =
      a μ + if lo < μ then gap r μ / (2 * r * K) * ∑ j ∈ range (k + K), ((K - l - j : ℕ) : ℝ) else 0 := by
    rw [eq, add_assoc, sum_range_add]
    simp only [forward_apply pos ha.measurable]
    rw [sum_ite_of_true (by simp), sum_ite_of_false (by simp)]
    simp [mul_sum, show ∀ j, K + a μ - (l + (a μ + j)) = K - l - j by omega]
  simp only [col, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  split_ifs
  · have total : (K : ℝ) ^ 2 * (K + 1) / 6 ≤ ∑ l : Fin (K + 1), ∑ j ∈ range (k + K), ((K - l - j : ℕ) : ℝ) := by
      refine le_trans ?_ ((sum_fin_quadratic K (K ^ 2 / 2) (-K) (1 / 2)).ge.trans (sum_le_sum fun l _ =>
        le_of_eq_of_le (by rw [Nat.cast_sub l.is_le]; ring) (tri _ _ (by omega))))
      linarith [sq_nonneg (K : ℝ), K.cast_nonneg (α := ℝ)]
    have := gap_nonneg r μ
    grw [← mul_sum, ← total]
    exact le_of_eq (by field_simp; ring)
  · grw [gap_le_of_nonneg r hμ.le]
    simp

theorem le_mass_backward (ha : IsCount n lo hi a) (low : 0 < lo) (pos : 0 < r) :
    (K + 1) * logMass (digits a) ≤ profileMass fun l : Fin (K + 1) => backward r K a l := by
  refine ((ha.hasDeg low).const_mul _).le (HasDeg.sum fun l => hasDeg_column low (ha.backward_inside pos l)) fun μ _ => ?_
  obtain ⟨k, eq⟩ := exists_add_of_le (Nat.le_floor (ha.le μ))
  have col (l : Fin (K + 1)) : ∑ j ∈ range ⌊n⌋₊, (backward r K a l j μ : ℝ) =
      a μ + gap r μ / (2 * r * K) * ∑ j ∈ range (a μ), descentCoefficient K (a μ) (l + j) := by
    simp only [eq, sum_range_add, backward_apply pos ha.measurable l.is_le]
    rw [sum_ite_of_true (by simp)]
    simp [sum_add_distrib, mul_sum]
  have odd : ∑ l : Fin (K + 1), ∑ j ∈ range (a μ), descentCoefficient K (a μ) (l + j) = 0 := by
    simp only [descentCoefficient, sum_sub_distrib, sub_eq_zero, sum_range]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun l => Fintype.sum_equiv Fin.revPerm _ _ fun j =>
      congrArg _ (by simp; omega)
  simp [col, sum_add_distrib, ← mul_sum, odd]

end FontaineMazurTheory.Heights
