import Gln.Reciprocity.FontaineMazur.Heights.GapFunction
import Gln.Reciprocity.FontaineMazur.Heights.Basic

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

variable {a b : ℝ → ℕ} {α β : DigitProfile} {n lo hi r : ℝ} {m K : ℕ}

theorem profile_apply {f : ℕ → ℝ → ℝ} {C : ℝ} (meas : ∀ j, Measurable (f j)) (nonneg : ∀ j μ, 0 ≤ f j μ)
    (le : ∀ μ, f 0 μ ≤ C) (anti : ∀ j μ, f (j + 1) μ ≤ f j μ) (j μ) : (profile f j μ : ℝ) = f j μ := by
  have an (μ) : Antitone (f · μ) := antitone_nat_of_succ_le (anti · μ)
  have h : ∃ α : DigitProfile, ∀ j μ, (α j μ : ℝ) = f j μ :=
    ⟨⟨fun j => ModP.Profile.ofLE (fun μ => (f j μ).toNNReal) (meas j).real_toNNReal 1 C.toNNReal fun μ => by
      rw [ModP.Profile.one_apply, mul_one]
      exact Real.toNNReal_le_toNNReal ((an μ j.zero_le).trans (le μ)),
      fun i j h μ => Real.toNNReal_le_toNNReal (an μ h)⟩, fun j μ => Real.coe_toNNReal _ (nonneg j μ)⟩
  rw [profile, dif_pos h]
  exact h.choose_spec j μ

private theorem gap_factor (pos : 0 < r) (K : ℕ) (μ : ℝ) :
    0 ≤ gap r μ / (2 * r * K) ∧ gap r μ / (2 * r * K) * K ≤ 1 := by
  have h := gap_nonneg r μ
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_one_of_le₀ (by gcongr; linarith [gap_le pos μ]) (by positivity)

private theorem gap_meas (r : ℝ) : Measurable (gap r) :=
  (continuous_gap.comp (.prodMk_right r)).measurable

theorem forward_apply (pos : 0 < r) (meas : Measurable a) (l j μ) : (forward r K lo a l j μ : ℝ) =
    if j < a μ then 1 else if lo < μ then gap r μ / (2 * r * K) * (K + a μ - (l + j) : ℕ) else 0 := by
  have le (j μ) (h : ¬j < a μ) : gap r μ / (2 * r * K) * (K + a μ - (l + j) : ℕ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) (gap_factor pos K μ).1).trans
      (gap_factor pos K μ).2
  refine profile_apply (C := 1) (fun j => ?_) (fun j μ => ?_) (fun μ => ?_) (fun j μ => ?_) j μ
  · exact .ite (measurableSet_lt measurable_const meas) measurable_const (.ite measurableSet_Ioi
      (((gap_meas r).div_const _).mul
        ((measurable_from_nat (f := fun x => ((K + x - (l + j) : ℕ) : ℝ))).comp meas)) measurable_const)
  · split_ifs
    exacts [zero_le_one, mul_nonneg (gap_factor pos K μ).1 (Nat.cast_nonneg _), le_rfl]
  · split_ifs with h
    exacts [le_rfl, le 0 μ h, zero_le_one]
  · split_ifs <;> first
      | omega | exact le_rfl | exact zero_le_one | exact le _ _ ‹_›
      | exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) (gap_factor pos K μ).1

theorem backward_apply (pos : 0 < r) (meas : Measurable a) {l} (le : l ≤ K) (j μ) :
    (backward r K a l j μ : ℝ) =
      if j < a μ then 1 + gap r μ / (2 * r * K) * descentCoefficient K (a μ) (l + j) else 0 := by
  have bound (j μ) (h : j < a μ) : |gap r μ / (2 * r * K) * descentCoefficient K (a μ) (l + j)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (gap_factor pos K μ).1]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _)
      (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)))
      (gap_factor pos K μ).1).trans (gap_factor pos K μ).2
  refine profile_apply (C := 2) (fun j => ?_) (fun j μ => ?_) (fun μ => ?_) (fun j μ => ?_) j μ
  · exact .ite (measurableSet_lt measurable_const meas) ((((gap_meas r).div_const _).mul
      ((measurable_from_nat (f := fun x => descentCoefficient K x (l + j))).comp meas)).const_add 1) measurable_const
  · split_ifs with h
    exacts [by linarith [(abs_le.1 (bound j μ h)).1], le_rfl]
  · split_ifs with h
    exacts [by linarith [(abs_le.1 (bound 0 μ h)).2], zero_le_two]
  · split_ifs with h h' h'
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub (Nat.cast_le.2 (by omega)) (Nat.cast_le.2 (by omega))) (gap_factor pos K μ).1)
    · omega
    · linarith [(abs_le.1 (bound j μ h')).1]
    · rfl

theorem logInner_eq_deg (pos : 0 < lo) (h : α.IsSupportedIn m lo hi) :
    logInner α β = deg fun μ => ∑ j ∈ range m, (α j μ * β j μ : ℝ) := h.logInner_eq pos β

theorem logMass_eq_deg (pos : 0 < lo) (h : α.IsSupportedIn m lo hi) :
    logMass α = deg fun μ => ∑ j ∈ range m, (α j μ : ℝ) := by
  rw [← DigitProfile.logInner_eq_logMass_of_eq_one_on_support (b := 1) fun _ _ _ => rfl,
    logInner_eq_deg pos h]
  simp

theorem digits_eq (h : Measurable a) : digits a = .ofCount a h := dif_pos h

theorem digits_zero_or_one (a : ℝ → ℕ) (j μ) : digits a j μ = 0 ∨ digits a j μ = 1 := by
  by_cases h : Measurable a
  · rw [digits_apply h]; split_ifs <;> simp
  · simp [digits, h]

theorem digits_le_one (a : ℝ → ℕ) : digits a ≤ 1 := DigitProfile.le_def.2 fun j μ => by
  rcases digits_zero_or_one a j μ with h | h <;> simp [h]

theorem digits_ne_zero (h : Measurable a) {j μ} : digits a j μ ≠ 0 ↔ j < a μ := by simp [digits_apply h]

theorem digits_mono (ha : Measurable a) (hb : Measurable b) (le : a ≤ b) : digits a ≤ digits b :=
  DigitProfile.le_def.2 fun j μ => by
    have : a μ ≤ b μ := le μ
    rw [digits_apply ha, digits_apply hb]
    split_ifs <;> first | omega | simp

@[simp] theorem digits_zero : digits 0 = 0 :=
  DigitProfile.ext fun j => ModP.Profile.ext fun μ => by simp [digits_apply measurable_zero]

theorem logInner_digits_self (a : ℝ → ℕ) : logInner (digits a) (digits a) = logMass (digits a) :=
  DigitProfile.logInner_eq_logMass_of_eq_one_on_support fun j μ => (digits_zero_or_one a j μ).resolve_left

theorem IsCount.isSupportedIn (h : IsCount n lo hi a) : (digits a).IsSupportedIn ⌊n⌋₊ lo hi :=
  digits_eq h.measurable ▸ DigitProfile.isSupportedIn_ofCount _ (fun μ => Nat.le_floor (h.le μ)) h.support

theorem IsCount.logMass_eq (h : IsCount n lo hi a) (pos : 0 < lo) : logMass (digits a) = deg (a ·) := by
  rw [logMass_eq_deg pos h.isSupportedIn]
  congr 1
  funext μ
  have le : a μ ≤ ⌊n⌋₊ := Nat.le_floor (h.le μ)
  have : {j ∈ range ⌊n⌋₊ | j < a μ} = range (a μ) := by ext j; simp only [mem_filter, mem_range]; omega
  simp [digits_apply h.measurable, apply_ite NNReal.toReal, this]

theorem IsCount.lebesgueWeight_eq (h : IsCount n lo hi a) (pos : 0 < lo) :
    lebesgueWeight (digits a) = wt (a ·) := by
  have := h.isSupportedIn.isCompactlySupported pos
  rw [digits_eq h.measurable] at this ⊢
  exact DigitProfile.lebesgueWeight_ofCount this

private theorem IsCount.integral_le (h : IsCount n lo hi a) {ν : MeasureTheory.Measure ℝ}
    (fin : ν (Set.Ioc lo hi) < ⊤) : ∫ μ, (a μ : ℝ) ∂ν ≤ n * ν.real (Set.Ioc lo hi) := by
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc lo hi)
    fun μ out => Nat.cast_eq_zero.2 (not_not.1 (mt (h.support μ) out))]
  exact (Real.le_norm_self _).trans
    (MeasureTheory.norm_setIntegral_le_of_norm_le_const fin fun μ _ => by simpa using h.le μ)

theorem IsCount.deg_mem (h : IsCount n lo hi a) (pos : 0 < lo) (le : lo ≤ hi) :
    deg (a ·) ∈ Set.Icc 0 (n * Real.log (hi / lo)) := by
  rw [deg, ← Real.integral_mulHaar, ← Real.mulHaar_real_Ioc pos le]
  exact ⟨by positivity, h.integral_le (Real.mulHaar_Ioc_lt_top pos hi)⟩

theorem IsCount.wt_mem (h : IsCount n lo hi a) (pos : 0 ≤ hi) : wt (a ·) ∈ Set.Icc 0 (n * hi) := by
  refine ⟨by unfold wt; positivity, (h.integral_le measure_Ioc_lt_top).trans
    (mul_le_mul_of_nonneg_left ?_ ((Nat.cast_nonneg _).trans (h.le 0)))⟩
  simp [pos]

theorem fits_iff : Fits m α ↔ ∃ g, IsIndicatorSum 2 m g ∧ ∀ j μ, α j μ ≠ 0 → j < g μ := by
  constructor
  · rintro ⟨θ, h, one⟩
    generalize e : 2 ^ m = q at h
    obtain @⟨r, g, -, stack⟩ := h
    obtain rfl := Nat.pow_right_injective le_rfl e
    exact ⟨g, stack, fun j μ ne => by simpa [DigitProfile.ofCount_apply] using one () j μ ne⟩
  · rintro ⟨g, stack, lt⟩
    exact ⟨_, .mk Nat.prime_two stack, fun _ j μ ne => by simp [DigitProfile.ofCount_apply, lt j μ ne]⟩

theorem Fits.mono {m'} (h : Fits m α) (le : m ≤ m') (under : ∀ j μ, β j μ ≠ 0 → α j μ ≠ 0) : Fits m' β := by
  obtain ⟨g, stack, lt⟩ := fits_iff.1 h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact fits_iff.2 ⟨_, stack.add (.indicator one_le_two one_pos k),
    fun j μ ne => (lt j μ (under j μ ne)).trans_le (Nat.le_add_right ..)⟩

theorem Fits.enlarge {m'} (h : Fits m α) (le : m ≤ m') : Fits m' α := h.mono le fun _ _ => id

theorem Fits.of_le (h : Fits m α) (le : β ≤ α) : Fits m β := HasWindowModulus.of_le h fun _ => le

theorem Fits.smul (h : Fits m α) (t : ℝ≥0) : Fits m (t • α) := HasWindowModulus.smul h t

theorem Fits.isCompactlySupported (h : Fits m α) : α.IsCompactlySupported :=
  HasWindowModulus.isCompactlySupported h ()

theorem fits_digits (h : IsIndicatorSum 2 m a) : Fits m (digits a) :=
  fits_iff.2 ⟨a, h, fun _ _ => (digits_ne_zero h.measurable).1⟩

theorem fits_zero (m : ℕ) : Fits m 0 := (fits_digits .zero).mono m.zero_le (by simp)

theorem logMass_stack (h : IsIndicatorSum 2 m a) : logMass (digits a) = m * Real.log 2 :=
  digits_eq h.measurable ▸ h.logMass_ofCount_eq_mul_log one_le_two

theorem Fits.exists_le (h : Fits m α) : ∃ g, IsIndicatorSum 2 m g ∧ ∀ t : ℝ≥0, α ≤ t • 1 → α ≤ t • digits g := by
  obtain ⟨g, stack, lt⟩ := fits_iff.1 h
  refine ⟨g, stack, fun t le => DigitProfile.le_def.2 fun j μ => ?_⟩
  by_cases ne : α j μ = 0
  · simp [ne]
  · simpa [digits_apply stack.measurable, lt j μ ne] using DigitProfile.le_def.1 le j μ

theorem Fits.logMass_le (h : Fits m α) (le : α ≤ 1) : logMass α ≤ m * Real.log 2 := by
  obtain ⟨g, stack, under⟩ := h.exists_le
  rw [← logMass_stack stack]
  exact MeasureTheory.integral_mono h.isCompactlySupported.integrable
    (fits_digits stack).isCompactlySupported.integrable fun x => by
      simpa using DigitProfile.le_def.1 (under 1 (by simpa using le)) x.1 x.2

theorem fits_of_isSupportedIn {d w : ℕ} (pos : 0 < lo) (h : α.IsSupportedIn d lo hi)
    (ratio : hi ≤ 2 ^ w * lo) (le : d * w ≤ m) : Fits m α :=
  Fits.enlarge (hasWindowModulus_of_isSupportedIn Nat.prime_two pos ratio fun _ => h) le

end FontaineMazurTheory.Heights
