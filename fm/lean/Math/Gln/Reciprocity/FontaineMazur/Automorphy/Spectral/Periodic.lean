import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.GeneralLinearLemmas

open MeasureTheory Filter Topology Set

namespace FontaineMazurTheory.Automorphy.Spectral

variable {K : Type} [Field K] [NumberField K] {n N : ℕ} {F F' : G K n → ℂ} {a : ℝ → G K n} {z : G K n}

theorem IsPeriodic.translate (h : IsPeriodic z F) (u : G K n) : IsPeriodic z fun g => F (g * u) :=
  ⟨fun γ g => by simp only [mul_assoc, h.1 γ], fun g => by simp only [mul_assoc, h.2]⟩

theorem IsPeriodic.comp₂ (h : IsPeriodic z F) (h' : IsPeriodic z F') (f : ℂ → ℂ → ℂ) : IsPeriodic z fun g => f (F g) (F' g) :=
  ⟨fun γ g => by simp only [h.1 γ, h'.1 γ], fun g => by simp only [h.2, h'.2]⟩

namespace IsRay

variable (ha : IsRay a)
include ha

theorem left_comm (t : ℝ) (g h : G K n) : a t * (g * h) = g * (a t * h) := by rw [← mul_assoc, ha.comm, mul_assoc]

theorem exists_periodic {Z M : ℝ} (hZ : 0 < Z) (d : ℝ) (aut : IsAutomorphic F) (cont : Continuous F) (level : Level N F)
    (le : ∀ g, ‖F g‖ ≤ M) : ∃ F', IsPeriodic (a Z) F' ∧ Continuous F' ∧ Level N F' ∧ (∀ g, ‖F' g‖ ≤ M) ∧
      ∀ g, |Automorphy.degree g - d| ≤ Z / 4 → F' g = F g := by
  obtain ⟨c, hc, e⟩ : ∃ c > 0, c * Z = 2 * Real.pi := ⟨2 * Real.pi / Z, by positivity, by field_simp⟩
  let τ (t : ℝ) := Real.arcsin (Real.sin (c * (t - d))) / c - (t - d)
  refine ⟨fun g => F (a (τ (Automorphy.degree g)) * g), ⟨fun γ g => ?_, fun g => ?_⟩,
    cont.comp ((ha.continuous.comp ((by fun_prop : Continuous τ).comp continuous_degree)).mul continuous_id),
    fun u h h' g => ?_, fun _ => le _, fun g hg => ?_⟩ <;> beta_reduce
  · rw [degree_mul, degree_rat, zero_add, ha.left_comm, aut]
  · rw [degree_mul, ha.degree, ← mul_assoc, ← ha.add]
    congr 3
    simp only [τ]
    rw [add_sub_assoc, mul_add, e, add_comm (2 * _), Real.sin_add_two_pi]; ring
  · rw [degree_mul, HasLevel.degree_eq h h', add_zero, ← mul_assoc, level u h h']
  · have one : a 0 = 1 := by simpa using ha.add 0 0
    obtain ⟨h1, h2⟩ := abs_le.1 hg
    simp only [τ]
    rw [Real.arcsin_sin (by nlinarith) (by nlinarith), mul_div_cancel_left₀ _ hc.ne', sub_self, one, one_mul]

theorem exists_mean (hn : 0 < n) : ∃ c : ℕ, ∀ᶠ N : ℕ in divisible, ∀ Z : ℕ, 2 ≤ Z → Z ≤ N →
    ∃ ν : Measure (G K n), IsProbabilityMeasure ν ∧ IsInvariant (a Z) ν ∧ ∀ F η, Bounded F → IsAutomorphic F →
      (∀ u ∈ near K n N, η ≤ ‖F u‖ ^ 2) → η ≤ N ^ c * ∫ g, ‖F g‖ ^ 2 ∂ν := by
  obtain ⟨ν, fin, inv, c, low⟩ := Facts.exists_measure K n hn
  let S (s t : ℝ) : Set (G K n) := Automorphy.degree ⁻¹' Ioc s t
  have meas (s t) : MeasurableSet (S s t) := continuous_degree.measurable measurableSet_Ioc
  have finite (s t) : IsFiniteMeasure (ν.restrict (S s t)) := isFiniteMeasure_restrict.2 (fin s t)
  have shift {F : G K n → ℂ} (aut : IsAutomorphic F) (s t h) :
      ∫ g in S s t, F (g * h) ∂ν = ∫ g in S (s + Automorphy.degree h) (t + Automorphy.degree h), F g ∂ν := by
    classical
    rw [← integral_indicator (meas ..), ← integral_indicator (meas ..), ← inv (indicator _ F) (fun γ g => ?_) h]
    · simp only [S, indicator_apply, mem_preimage, mem_Ioc, degree_mul, add_lt_add_iff_right, add_le_add_iff_right]
    · simp only [S, indicator_apply, mem_preimage, degree_mul, degree_rat, zero_add, aut γ]
  have add {F : G K n → ℂ} (hF : Bounded F) {r s t} (h : r ≤ s) (h' : s ≤ t) :
      ∫ g in S r t, F g ∂ν = ∫ g in S r s, F g ∂ν + ∫ g in S s t, F g ∂ν := by
    rw [← setIntegral_union ((Ioc_disjoint_Ioc_of_le le_rfl).preimage _) (meas ..) (hF.integrable (ν.restrict (S r s)))
      (hF.integrable _), ← preimage_union, Ioc_union_Ioc_eq_Ioc h h']
  have same {F Z} (hF : Bounded F) (per : IsPeriodic (a Z) F) (hZ : 0 ≤ Z) (s t) :
      ∫ g in S s (s + Z), F g ∂ν = ∫ g in S t (t + Z), F g ∂ν := by
    wlog le : s ≤ t generalizing s t with H
    · exact (H t s (le_of_not_ge le)).symm
    have e := shift per.1 s t (a Z)
    simp only [← ha.comm, per.2, ha.degree] at e
    linear_combination add hF le (le_add_of_nonneg_right hZ) -
      add hF (r := s) (t := t + Z) (le_add_of_nonneg_right hZ) (by linarith) + e
  have vol (Z : ℕ) : ν.real (S (-1) (-1 + Z)) = Z * ν.real (S 0 (0 + 1)) := by
    induction Z with
    | zero => simp [S]
    | succ Z ih =>
      have e := add (.const 1) (r := -1) (s := -1 + Z) (t := -1 + Z + 1) (by simp) (by linarith)
      rw [same (Z := 1) (.const 1) ⟨fun _ _ => rfl, fun _ => rfl⟩ zero_le_one _ 0] at e
      simp only [setIntegral_const, Complex.real_smul, mul_one, ← Complex.ofReal_add, Complex.ofReal_inj] at e
      rw [Nat.cast_succ, ← add_assoc, e, ih]; ring
  refine ⟨c + 2, ?_⟩
  filter_upwards [low, eventually_ge (ν.real (S 0 (0 + 1)))] with N low big Z two le
  have pos : (0 : ℝ) < N := mod_cast (by omega)
  have low' (T) (m : MeasurableSet T) (i : ∀ γ g, rat K γ * g ∈ T ↔ g ∈ T) (sub : near K n N ⊆ T) :
      ((N : ℝ) ^ c)⁻¹ ≤ (ν.restrict (S (-1) (-1 + Z))).real T := by
    rw [measureReal_restrict_apply m]
    have : (2 : ℝ) ≤ Z := mod_cast two
    exact (low T m i sub).trans (measureReal_mono (inter_subset_inter_right _ (preimage_mono
      (Ioc_subset_Ioc_right (by linarith)))) (measure_ne_top_of_subset inter_subset_right (fin _ _)))
  have total : 0 < ν.real (S (-1) (-1 + Z)) :=
    lt_of_lt_of_le (by positivity) ((low' univ .univ (by simp) (by simp)).trans_eq (by simp))
  refine ⟨ProbabilityTheory.cond ν (S (-1) (-1 + Z)),
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (ENNReal.toReal_pos_iff.1 total).1.ne' (fin _ _),
    fun F hF per h => ?_, fun F η hF aut ge => ?_⟩ <;> simp only [ProbabilityTheory.cond, integral_smul_measure]
  · rw [shift per.1, add_right_comm, same hF per Z.cast_nonneg _ (-1)]
  rw [ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  rcases le_total η 0 with hη | hη
  · exact hη.trans (by positivity)
  have int : Integrable (fun g => ‖F g‖ ^ 2) (ν.restrict (S (-1) (-1 + Z))) := by
    simpa only [norm_mul, sq] using ((hF.mul hF).integrable (ν.restrict (S (-1) (-1 + Z)))).norm
  have markov := (mul_le_mul_of_nonneg_left (low' {g | η ≤ ‖F g‖ ^ 2}
    (measurableSet_le measurable_const (hF.1.norm.pow 2).measurable) (fun γ g => by simp only [mem_setOf_eq, aut γ]) ge)
    hη).trans (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) int η)
  have upper : ν.real (S (-1) (-1 + Z)) ≤ N * N := by rw [vol]; gcongr
  calc η = N ^ (c + 2) * (((N : ℝ) * N)⁻¹ * (η * ((N : ℝ) ^ c)⁻¹)) := by field_simp; ring
    _ ≤ _ := by gcongr

end IsRay

end FontaineMazurTheory.Automorphy.Spectral
