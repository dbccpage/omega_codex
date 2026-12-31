import Gln.Reciprocity.FontaineMazur.BaseCurve.Degree.LowFrequencyDivisor

noncomputable section

open Real Filter Topology MeasureTheory

namespace FontaineMazurTheory.BaseCurve.Degree

def unit (n : ℕ) : ℝ := ((max 1 n : ℝ) ^ 3)⁻¹

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit; positivity

theorem eventually_unit_eq : ∀ᶠ n : ℕ in atTop, unit n = ((n : ℝ) ^ 3)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [unit, max_eq_right (by exact_mod_cast hn)]

theorem tendsto_unit : Tendsto unit atTop (𝓝 0) :=
  (((tendsto_pow_atTop three_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr'
    (eventually_unit_eq.mono fun _ h => h.symm)

theorem eventually_unit_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, unit n * M ≤ ε :=
  (tendsto_unit.mul_const M).eventually_le_const (by simpa using hε)

theorem eventually_unit_mul_sq_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, unit n * M * n ^ 2 ≤ ε := by
  filter_upwards [eventually_unit_eq, eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat M).eventually_le_const hε] with n eq pos le
  refine le_of_eq_of_le ?_ le
  rw [eq]; field_simp

theorem eventually_mul_exp_le_unit (M : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M * exp (-c * n) ≤ ε * unit n := by
  filter_upwards [eventually_unit_eq, eventually_mul_exp_le M hc hε] with n eq le
  rwa [eq]

theorem integrable_exp_neg_abs_div {a : ℝ} (ha : 0 < a) : Integrable fun u : ℝ => exp (-|u| / a) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0)]
  refine .union ((integrableOn_exp_mul_Iic (inv_pos.2 ha) 0).congr_fun (fun u hu => ?_) measurableSet_Iic)
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.2 ha)) 0).congr_fun (fun u hu => ?_)
      measurableSet_Ioi)
  · simp only [abs_of_nonpos (show u ≤ 0 from hu)]; congr 1; ring
  · simp only [abs_of_pos (show 0 < u from hu)]; congr 1; ring

structure Decays (E : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ E
  continuous : Continuous E
  bound : ∃ K ≥ (0 : ℝ), ∀ u, E u ≤ K * exp (u / 2) ∧ E u ≤ K * exp (-3 * u / 2)

namespace Decays

variable {E F : ℝ → ℝ}

theorem add (hE : Decays E) (hF : Decays F) : Decays (E + F) := by
  obtain ⟨K, hK, h⟩ := hE.bound
  obtain ⟨K', hK', h'⟩ := hF.bound
  refine ⟨add_nonneg hE.nonneg hF.nonneg, hE.continuous.add hF.continuous, K + K', by positivity,
    fun u => ?_⟩
  simp only [Pi.add_apply]
  constructor <;> linarith [h u, h' u]

theorem smul (hE : Decays E) {t : ℝ} (ht : 0 ≤ t) : Decays (t • E) := by
  obtain ⟨K, hK, h⟩ := hE.bound
  refine ⟨smul_nonneg ht hE.nonneg, hE.continuous.const_smul t, t * K, by positivity, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (h u).1 ht, mul_le_mul_of_nonneg_left (h u).2 ht⟩

theorem mono (hE : Decays E) (nonneg : 0 ≤ F) (continuous : Continuous F) (le : F ≤ E) : Decays F :=
  have ⟨K, hK, h⟩ := hE.bound
  ⟨nonneg, continuous, K, hK, fun u => ⟨(le u).trans (h u).1, (le u).trans (h u).2⟩⟩

theorem exists_le_exp (hE : Decays E) :
    ∃ K ≥ (0 : ℝ), ∀ u, E u ≤ K * exp (-|u| / 2) ∧ exp u * E u ≤ K * exp (-|u| / 2) := by
  obtain ⟨K, hK, h⟩ := hE.bound
  have key {u a} (h : E u ≤ K * exp a) (h₁ : a ≤ -|u| / 2) (h₂ : u + a ≤ -|u| / 2) :
      E u ≤ K * exp (-|u| / 2) ∧ exp u * E u ≤ K * exp (-|u| / 2) := by
    refine ⟨h.trans (by gcongr), ?_⟩
    calc _ ≤ exp u * (K * exp a) := by gcongr
      _ = K * exp (u + a) := by rw [exp_add]; ring
      _ ≤ _ := by gcongr
  refine ⟨K, hK, fun u => ?_⟩
  rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩
  · exact key (h u).2 (by linarith) (by linarith)
  · exact key (h u).1 (by linarith) (by linarith)

theorem exists_le (hE : Decays E) : ∃ K ≥ (0 : ℝ), ∀ u, E u ≤ K :=
  have ⟨K, hK, h⟩ := hE.exists_le_exp
  ⟨K, hK, fun u => (h u).1.trans (mul_le_of_le_one_right hK
    (exp_le_one_iff.2 (by linarith [abs_nonneg u])))⟩

theorem integrable (hE : Decays E) : Integrable E :=
  have ⟨K, _, h⟩ := hE.exists_le_exp
  ((integrable_exp_neg_abs_div two_pos).const_mul K).mono' hE.continuous.aestronglyMeasurable <|
    .of_forall fun u => (norm_of_nonneg (hE.nonneg u)).trans_le (h u).1

theorem integrable_exp_mul (hE : Decays E) : Integrable fun u => exp u * E u :=
  have ⟨K, _, h⟩ := hE.exists_le_exp
  ((integrable_exp_neg_abs_div two_pos).const_mul K).mono'
    (continuous_exp.mul hE.continuous).aestronglyMeasurable <|
    .of_forall fun u => (norm_of_nonneg (mul_nonneg (exp_pos u).le (hE.nonneg u))).trans_le (h u).2

theorem exists_sum_le (hE : Decays E) : ∃ M ≥ (0 : ℝ), ∀ p : ℕ, p.Prime → ∀ (u : ℝ) (s : Finset ℤ),
    ∑ i ∈ s, E (u + i * log p) ≤ M := by
  obtain ⟨K, hK, h⟩ := hE.exists_le_exp
  obtain ⟨M, hM, sum⟩ := exists_sum_exp_neg_abs_le
  refine ⟨K * M, by positivity, fun p hp u s => ?_⟩
  have half : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9])
    (log_le_log two_pos (by exact_mod_cast hp.two_le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum s u _ half) hK)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (h _).1.trans ?_
  gcongr K * exp ?_
  linarith [abs_nonneg (u + i * log p)]

theorem eventually_le_integral (hE : Decays E) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (∫ u, exp u * E u) - ε * unit n ≤ ∫ u in Set.Icc (-(n / 8) : ℝ) (n / 8), exp u * E u := by
  obtain ⟨K, hK, h⟩ := hE.exists_le_exp
  filter_upwards [eventually_mul_exp_le_unit (K * ∫ u : ℝ, exp (-|u| / 4)) (c := 1 / 32)
    (by norm_num) hε] with n hn
  have bound := (integrable_exp_neg_abs_div four_pos).const_mul (K * exp (-(1 / 32) * n))
  have : ∫ u in (Set.Icc (-(n / 8) : ℝ) (n / 8))ᶜ, exp u * E u ≤
      ∫ u : ℝ, K * exp (-(1 / 32) * n) * exp (-|u| / 4) := by
    refine (setIntegral_mono_on hE.integrable_exp_mul.integrableOn bound.integrableOn
      measurableSet_Icc.compl fun u hu => (h u).2.trans ?_).trans
      (setIntegral_le_integral bound (.of_forall fun u => by positivity))
    have : (n / 8 : ℝ) < |u| := not_le.1 fun le => hu (abs_le.1 le)
    rw [mul_assoc, ← exp_add]
    gcongr K * exp ?_
    linarith
  rw [integral_const_mul] at this
  linarith [integral_add_compl (measurableSet_Icc (a := (-(n / 8) : ℝ)) (b := n / 8))
    hE.integrable_exp_mul]

theorem eventually_sum_le (hE : Decays E) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
    |u| ≤ n / 8 → ∑ p ∈ primeRange n, log p / p * E (u - log p) ≤ ε := by
  obtain ⟨K, hK, h⟩ := hE.bound
  obtain ⟨M, M0, hM⟩ := exists_sum_log_div_mul_le hK fun u => (h u).1
  filter_upwards [eventually_mul_exp_le_unit M (c := 1 / 16) (by norm_num) one_pos,
    eventually_unit_mul_le 1 hε] with n h₁ h₂ u hu
  refine (hM _ (n / 2) u fun p hp => (mem_primeRange.1 hp).2.1).trans ?_
  have : M * exp (u / 2 - n / 2 / 4) ≤ M * exp (-(1 / 16) * n) := by
    gcongr M * exp ?_
    linarith [le_abs_self u]
  linarith

end Decays

end FontaineMazurTheory.BaseCurve.Degree
