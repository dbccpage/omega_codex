import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open DigitProfile MeasureTheory Metric

variable {lo hi : ℝ}

theorem window_add_adjacent {mid : ℝ} (h : lo ≤ mid) (h' : mid ≤ hi) : window 1 lo mid + window 1 mid hi = window 1 lo hi :=
  profile_ext fun j μ => by
    show window 1 lo mid j μ + window 1 mid hi j μ = _
    simp only [window_apply, Set.mem_Ioc]
    split_ifs <;> simp <;> grind

theorem logInner_eq_intervalIntegral {a b : DigitProfile} (pos : 0 < lo) (le : lo ≤ hi) (inside : a.IsSupportedIn 1 lo hi) (f : ℝ → ℝ)
    (eq : ∀ μ, lo < μ → μ ≤ hi → (a 0 μ * b 0 μ : ℝ) = f μ * μ) : logInner a b = ∫ μ in lo..hi, f μ := by
  rw [OneDigit.logInner_eq ⟨_, pos, _, inside⟩, intervalIntegral.integral_of_le le,
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Set.Ioc lo hi) measurableSet_Ioi (fun _ h => pos.trans h.1)
      fun μ h => by simp [not_not.1 fun ne => h.2 (inside (i := 0) ne).2]]
  exact setIntegral_congr_fun measurableSet_Ioc fun μ h => div_eq_of_eq_mul (pos.trans h.1).ne' (eq μ h.1 h.2)

theorem logInner_window_firstDigitRamp {l h : ℝ} (pos : 0 < lo) (h1 : lo ≤ l) (h2 : l ≤ h) (h3 : h ≤ hi) :
    logInner (window 1 l h) (firstDigitRamp lo hi) = h - l := by
  simpa using logInner_eq_intervalIntegral (b := firstDigitRamp lo hi) (pos.trans_le h1) h2 (isSupportedIn_window _ _ _) (fun _ => 1) fun μ a b => by
    simp [window_apply, firstDigitRamp_apply pos.le, a, b, h1.trans_lt a, b.trans h3]

theorem logInner_window_self (pos : 0 < lo) (le : lo ≤ hi) : logInner (window 1 lo hi) (window 1 lo hi) = log (hi / lo) := by
  rw [logInner_eq_logMass_of_eq_one_on_support (by simp +contextual [window_apply]), logMass_window pos le, Nat.cast_one, one_mul]

theorem exists_steps (γ : Profile) {t : ℝ≥0} (le : ∀ μ, γ μ ≤ t) : ∃ c : ℕ → ℤ → ℝ≥0, (∀ n i, c n i ≤ t) ∧
    ∀ᵐ μ : ℝ, Tendsto (fun n : ℕ => c n ⌈(n + 1) * μ⌉) atTop (𝓝 (γ μ)) := by
  refine ⟨fun n i => min (⨍ x in closedBall (i / (n + 1) : ℝ) (1 / (n + 1)), (γ x : ℝ)).toNNReal t, fun _ _ => min_le_right .., ?_⟩
  have loc : LocallyIntegrable fun x => (γ x : ℝ) := (locallyIntegrable_const (t : ℝ)).mono
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall (by simpa using le))
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume loc 1] with μ h
  have := h (fun n : ℕ => (⌈(n + 1) * μ⌉ / (n + 1) : ℝ)) (fun n => 1 / (n + 1))
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩) (.of_forall fun n => by
      rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff]
      constructor <;> field_simp <;> (try rw [mul_comm μ]) <;> linarith [Int.le_ceil ((n + 1) * μ), Int.ceil_lt_add_one ((n + 1) * μ)])
  simpa only [Real.toNNReal_coe, min_eq_left (le μ)] using (tendsto_real_toNNReal this).min (tendsto_const_nhds (x := t))

theorem profile_induction (pos : 0 < lo) {P : (κ → DigitProfile) → Prop} (zero : P 0)
    (single : ∀ k l h (t : ℝ≥0), lo ≤ l → l ≤ h → h ≤ hi → P (t • Pi.single k (window 1 l h)))
    (add : ∀ a b, (∀ k, ((a + b) k).IsSupportedIn 1 lo hi) → profileInner a b = 0 → P a → P b → P (a + b))
    (limit : ∀ a (b : ℕ → _), (∀ n k, ((a + b n) k).IsSupportedIn 1 lo hi) →
      (∀ c, Tendsto (fun n => profileInner (b n) c) atTop (𝓝 (profileInner a c))) →
      Tendsto (fun n => profileInner (b n) (b n) + profileInner a a - 2 * profileInner (b n) a) atTop (𝓝 0) → (∀ n, P (b n)) → P a)
    {a : κ → DigitProfile} (inside : ∀ k, (a k).IsSupportedIn 1 lo hi) : P a := by
  obtain ⟨t, bounded⟩ := exists_le_smul_one a
  choose c le lim using fun k => exists_steps (a k 0) (t := t) fun μ => by simpa using bounded k 0 μ
  have steps (n : ℕ) (S : Finset (κ × ℤ)) : ∃ b, P b ∧ ∀ k j μ,
      b k j μ = if (j < 1 ∧ μ ∈ Set.Ioc lo hi) ∧ (k, ⌈(n + 1) * μ⌉) ∈ S then c k n ⌈(n + 1) * μ⌉ else 0 := by
    induction S using Finset.induction with
    | empty => exact ⟨0, zero, by simp⟩
    | insert q S new ih =>
      obtain ⟨b, hb, eq⟩ := ih
      obtain ⟨k, i⟩ := q
      obtain ⟨b', hb', eq'⟩ : ∃ b, P b ∧ ∀ k' j μ, b k' j μ = if (j < 1 ∧ μ ∈ Set.Ioc lo hi) ∧ k' = k ∧ ⌈(n + 1) * μ⌉ = i then c k n i else 0 := by
        have hn : (0 : ℝ) < n + 1 := by positivity
        simp only [Int.ceil_eq_iff, ← div_lt_iff₀' hn, ← le_div_iff₀' hn, Set.mem_Ioc]
        generalize ((i - 1) / (n + 1) : ℝ) = l, (i / (n + 1) : ℝ) = h
        by_cases le : max lo l ≤ min hi h
        · refine ⟨_, single k _ _ (c k n i) (le_max_left ..) le (min_le_left ..), fun k' j μ => ?_⟩
          by_cases e : k' = k <;> simp [e, window_apply]
          grind
        · exact ⟨0, zero, fun k' j μ => (if_neg (by grind)).symm⟩
      have value (k j μ) : (b + b') k j μ = b k j μ + b' k j μ := rfl
      refine ⟨_, add b b' (fun k j μ => ?_) (Finset.sum_eq_zero fun k _ => integral_eq_zero_of_ae (.of_forall fun x => ?_)) hb hb', fun k j μ => ?_⟩ <;>
        simp only [value, eq, eq', Finset.mem_insert, Prod.mk.injEq, Pi.zero_apply, mul_eq_zero, NNReal.coe_eq_zero] <;> clear * - new <;> grind
  choose b hb eq using fun n : ℕ => steps n (.univ ×ˢ .Icc ⌈(n + 1) * lo⌉ ⌈(n + 1) * hi⌉)
  replace eq (n : ℕ) (k j μ) : b n k j μ = if j < 1 ∧ μ ∈ Set.Ioc lo hi then c k n ⌈(n + 1) * μ⌉ else 0 :=
    (eq ..).trans (if_congr (and_iff_left_of_imp fun ⟨_, _, _⟩ => by simp; constructor <;> gcongr) rfl rfl)
  have under (n) : b n ≤ fun _ => t • window 1 lo hi := fun k j μ => by
    show b n k j μ ≤ t * window 1 lo hi j μ
    rw [eq, window_apply]; split_ifs <;> simp [le]
  have ae : ∀ᵐ μ, ∀ k j, Tendsto (b · k j μ) atTop (𝓝 (a k j μ)) := (ae_all_iff.2 lim).mono fun μ h k j => by
    by_cases mem : j < 1 ∧ μ ∈ Set.Ioc lo hi
    · simp only [eq, if_pos mem]; exact Nat.lt_one_iff.1 mem.1 ▸ h k
    · simp only [eq, if_neg mem, not_not.1 fun ne => mem (inside k ne), tendsto_const_nhds]
  have compact (_ : κ) := (isCompactlySupported_window 1 pos hi).smul t
  have weak (c) := tendsto_profileInner (b' := fun _ => c) compact under (fun _ => le_rfl) ae (.of_forall fun _ _ _ => tendsto_const_nhds)
  refine limit a b (fun n k => (inside k).add (((isSupportedIn_window _ _ _).smul t).of_le (under n k))) weak ?_ hb
  simpa [two_mul (profileInner a a)] using
    ((tendsto_profileInner compact under under ae ae).add_const (profileInner a a)).sub ((weak a).const_mul 2)

end FontaineMazurTheory.Window
