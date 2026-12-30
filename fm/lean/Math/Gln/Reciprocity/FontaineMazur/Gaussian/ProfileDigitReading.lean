import Gln.Reciprocity.FontaineMazur.Gaussian.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

open MeasureTheory Set

variable {D E : ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {N : ℕ} {n s t c : ℝ}

theorem count_nonneg (D : ℝ → ℝ) (j u : ℝ) : 0 ≤ count D j u := by unfold count; positivity

theorem count_le_one (D : ℝ → ℝ) (j u : ℝ) : count D j u ≤ 1 := by grind [count]

theorem count_mul_count (D E : ℝ → ℝ) : count D * count E = count (D ⊓ E) := by
  ext j u
  simp only [Pi.mul_apply, count, Pi.inf_apply]
  grind

theorem exists_step_bounds (hD : IsStep D) :
    ∃ (n : ℕ) (R : ℝ), (∀ u, D u ≤ n) ∧ ∀ u, D u ≠ 0 → -R < u ∧ u ≤ R := by
  obtain ⟨C, hC⟩ := hD.finite_range.bddAbove
  obtain ⟨R, -, hR⟩ := hD.hasCompactSupport.exists_pos_le_norm
  refine ⟨⌈C⌉₊, R, fun u => (hC ⟨u, rfl⟩).trans (Nat.le_ceil C), fun u ne => ?_⟩
  have : |u| < R := not_le.1 fun le => ne (hR u le)
  grind

theorem under_count (hD : IsStep D) : Under D (count D) :=
  ⟨hD, count_nonneg D, fun u j j' le => by grind [count],
    fun _ => .ite (measurableSet_le measurable_const hD.regular.measurable) measurable_const
      measurable_const, 1, zero_le_one, by simp⟩

theorem under_stairs (n s t : ℝ) : Under (n • block s t) (stairs n s t) := by
  refine ⟨(IsStep.block s t).smul n, fun j u => ?_, fun u j j' le => ?_,
    fun j => (Regular.block s t).measurable.const_mul _, |n|, abs_nonneg n, fun j pos u => ?_⟩
  all_goals
    simp only [stairs, count, Pi.smul_apply, block_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    grind

theorem Under.zero (hD : IsStep D) : Under D 0 :=
  ⟨hD, fun _ _ => le_rfl, fun _ => antitone_const, fun _ => measurable_const, 0, le_rfl, by simp⟩

theorem Under.mono (ha : Under D a) (hE : IsStep E) (le : D ≤ E) : Under E a := by
  obtain ⟨C, hC, bound⟩ := ha.le
  refine { ha with isStep := hE, le := ⟨C, hC, fun j pos u => (bound j pos u).trans ?_⟩ }
  have : D u ≤ E u := le u
  gcongr
  grind [count]

theorem Under.add (ha : Under D a) (hb : Under D b) : Under D (a + b) := by
  obtain ⟨C, hC, le⟩ := ha.le
  obtain ⟨C', hC', le'⟩ := hb.le
  exact ⟨ha.isStep, fun j u => add_nonneg (ha.nonneg j u) (hb.nonneg j u),
    fun u => (ha.antitone u).add (hb.antitone u), fun j => (ha.measurable j).add (hb.measurable j),
    C + C', by positivity, fun j pos u => (add_le_add (le j pos u) (le' j pos u)).trans_eq (by ring)⟩

theorem Under.sum {ι : Type*} {S : Finset ι} {a : ι → ℝ → ℝ → ℝ} (hD : IsStep D)
    (ha : ∀ k ∈ S, Under D (a k)) : Under D (∑ k ∈ S, a k) :=
  Finset.sum_induction _ _ (fun _ _ => .add) (.zero hD) ha

theorem Under.smul (ha : Under D a) (hc : 0 ≤ c) : Under D (c • a) := by
  obtain ⟨C, hC, le⟩ := ha.le
  exact ⟨ha.isStep, fun j u => mul_nonneg hc (ha.nonneg j u), fun u => (ha.antitone u).const_mul hc,
    fun j => (ha.measurable j).const_mul c, c * C, by positivity,
    fun j pos u => (mul_le_mul_of_nonneg_left (le j pos u) hc).trans_eq (by ring)⟩

theorem Under.bounded (ha : Under D a) : ∃ C ≥ 0, ∀ j > 0, ∀ u, a j u ≤ C :=
  ha.le.imp fun _ h => ⟨h.1, fun j pos u =>
    (h.2 j pos u).trans (mul_le_of_le_one_right h.1 (count_le_one ..))⟩

theorem Under.mul (ha : Under D a) (hb : Under E b) : Under D (a * b) := by
  obtain ⟨C, hC, le⟩ := ha.le
  obtain ⟨C', hC', le'⟩ := hb.bounded
  exact ⟨ha.isStep, fun j u => mul_nonneg (ha.nonneg j u) (hb.nonneg j u),
    fun u j j' h => mul_le_mul (ha.antitone u h) (hb.antitone u h) (hb.nonneg ..) (ha.nonneg ..),
    fun j => (ha.measurable j).mul (hb.measurable j), C * C', by positivity, fun j pos u =>
      (mul_le_mul_of_nonneg (le j pos u) (le' j pos u) (ha.nonneg ..) hC').trans_eq (by ring)⟩

theorem Under.eq_zero (ha : Under D a) {j u : ℝ} (pos : 0 < j) (lt : D u < j) : a j u = 0 := by
  obtain ⟨C, -, le⟩ := ha.le
  exact le_antisymm (by simpa [count, lt.not_ge] using le j pos u) (ha.nonneg j u)

theorem Under.atDigits_apply (ha : Under D a) (pos : 0 < N) (j μ) :
    (atDigits N a j μ : ℝ) = if 0 < μ then a ((j + 1) / N) (Real.log μ) else 0 := by
  obtain ⟨C, hC, le⟩ := ha.bounded
  refine Classical.epsilon_spec (p := fun α : DigitProfile =>
    ∀ j μ, (α j μ : ℝ) = if 0 < μ then a ((j + 1) / N) (Real.log μ) else 0) ?_ j μ
  let f (j : ℕ) (μ : ℝ) := if 0 < μ then a ((j + 1) / N) (Real.log μ) else 0
  have hf (j) : Measurable (f j) :=
    .ite measurableSet_Ioi ((ha.measurable _).comp Real.measurable_log) measurable_const
  have bound (j μ) : f j μ ∈ Icc 0 C := by
    simp only [f]
    split_ifs
    exacts [⟨ha.nonneg .., le _ (by positivity) _⟩, ⟨le_rfl, hC⟩]
  have anti (μ) {j j'} (h : j ≤ j') : f j' μ ≤ f j μ := by
    simp only [f]
    split_ifs
    exacts [ha.antitone _ (by gcongr), le_rfl]
  exact ⟨⟨fun j => ⟨fun μ => (f j μ).toNNReal, (hf j).real_toNNReal, C.toNNReal,
    forall_mem_range.2 fun μ => Real.toNNReal_le_toNNReal (bound j μ).2⟩,
    fun j j' h μ => Real.toNNReal_le_toNNReal (anti μ h)⟩, fun j μ => Real.coe_toNNReal _ (bound j μ).1⟩

theorem profile_ext {α β : DigitProfile} (h : ∀ j μ, (α j μ : ℝ) = β j μ) : α = β :=
  DigitProfile.ext fun j => Profile.ext fun μ => NNReal.eq (h j μ)

theorem Under.atDigits_add (ha : Under D a) (hb : Under D b) (pos : 0 < N) :
    atDigits N (a + b) = atDigits N a + atDigits N b := profile_ext fun j μ => by
  change _ = (atDigits N a j μ : ℝ) + atDigits N b j μ
  rw [(ha.add hb).atDigits_apply pos, ha.atDigits_apply pos, hb.atDigits_apply pos]
  split_ifs <;> simp

theorem Under.atDigits_smul (ha : Under D a) (c : ℝ≥0) (pos : 0 < N) :
    atDigits N ((c : ℝ) • a) = c • atDigits N a := profile_ext fun j μ => by
  change _ = (c : ℝ) * atDigits N a j μ
  rw [(ha.smul c.coe_nonneg).atDigits_apply pos, ha.atDigits_apply pos]
  split_ifs <;> simp

theorem measurable_digits (hD : IsStep D) (N : ℕ) : Measurable (digits N D) :=
  .ite measurableSet_Ioi ((hD.regular.measurable.comp Real.measurable_log).mul_const _).nat_floor
    measurable_const

theorem lt_floor_iff_div_le {j : ℕ} (pos : 0 < N) : j < ⌊n * N⌋₊ ↔ (j + 1) / N ≤ n := by
  rw [← Nat.add_one_le_iff, Nat.le_floor_iff' (by omega), div_le_iff₀ (by positivity)]
  simp

theorem atDigits_count (hD : IsStep D) (pos : 0 < N) :
    atDigits N (count D) = ofCount (digits N D) (measurable_digits hD N) := profile_ext fun j μ => by
  rw [(under_count hD).atDigits_apply pos, ofCount_apply]
  by_cases h : 0 < μ <;> simp [h, digits, count, lt_floor_iff_div_le pos, apply_ite NNReal.toReal]

theorem atDigits_count_le_one (hD : IsStep D) (pos : 0 < N) : atDigits N (count D) ≤ 1 :=
  le_def.2 fun j μ => by
    rw [atDigits_count hD pos, ofCount_apply]
    split_ifs <;> simp

theorem Under.exists_le_smul (ha : Under D a) :
    ∃ C : ℝ≥0, ∀ N > 0, atDigits N a ≤ C • atDigits N (count D) := by
  obtain ⟨C, hC, le⟩ := ha.le
  lift C to ℝ≥0 using hC
  refine ⟨C, fun N pos => le_def.2 fun j μ => ?_⟩
  change (atDigits N a j μ : ℝ) ≤ C * atDigits N (count D) j μ
  rw [ha.atDigits_apply pos, (under_count ha.isStep).atDigits_apply pos]
  split_ifs
  exacts [le _ (by positivity) _, by simp]

theorem Under.exists_le_smul_one (ha : Under D a) : ∃ C : ℝ≥0, ∀ N > 0, atDigits N a ≤ C • 1 :=
  ha.exists_le_smul.imp fun _ h N pos =>
    (h N pos).trans (smul_le_smul_of_nonneg_left (atDigits_count_le_one ha.isStep pos) zero_le)

theorem Under.isSupportedIn (ha : Under D a) {n : ℕ} (le : ∀ u, D u ≤ n)
    (support : ∀ u, D u ≠ 0 → s < u ∧ u ≤ t) (pos : 0 < N) :
    (atDigits N a).IsSupportedIn (n * N) (Real.exp s) (Real.exp t) := by
  intro j μ ne
  rw [← NNReal.coe_ne_zero, ha.atDigits_apply pos, ite_ne_right_iff] at ne
  have hj : (0 : ℝ) < (j + 1) / N := by positivity
  have under := not_lt.1 (mt (ha.eq_zero hj) ne.2)
  obtain ⟨lo, hi⟩ := support _ (hj.trans_le under).ne'
  refine ⟨?_, (Real.lt_log_iff_exp_lt ne.1).1 lo, (Real.log_le_iff_le_exp ne.1).1 hi⟩
  have := (lt_floor_iff_div_le pos).2 (under.trans (le _))
  rwa [← Nat.cast_mul, Nat.floor_natCast] at this

theorem Under.exists_isSupportedIn (ha : Under D a) :
    ∃ n : ℕ, ∃ lo > 0, ∃ hi, ∀ N > 0, (atDigits N a).IsSupportedIn (n * N) lo hi := by
  obtain ⟨n, R, le, support⟩ := exists_step_bounds ha.isStep
  exact ⟨n, _, Real.exp_pos _, _, fun N => ha.isSupportedIn le support⟩

theorem Under.isCompactlySupported (ha : Under D a) (pos : 0 < N) :
    (atDigits N a).IsCompactlySupported := by
  obtain ⟨n, lo, hlo, hi, h⟩ := ha.exists_isSupportedIn
  exact (h N pos).isCompactlySupported hlo

theorem integral_Ioi_eq_interval {g : ℝ → ℝ} (hn : 0 ≤ n) (zero : ∀ j > n, g j = 0) :
    ∫ j in Ioi 0, g j = ∫ j in 0..n, g j := by
  rw [intervalIntegral.integral_of_le hn]
  exact setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun j h => zero j (by grind)

theorem tendsto_sum_of_antitone {g : ℝ → ℝ} (anti : Antitone g) (n : ℕ) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (n * N), g ((k + 1) / N)) / N) atTop
      (𝓝 (∫ j in 0..n, g j)) := by
  have key : ∀ᶠ N : ℕ in atTop, (∑ k ∈ Finset.range (n * N), g ((k + 1) / N)) / N ∈
      Icc ((∫ j in 0..n, g j) + (g n - g 0) / N) (∫ j in 0..n, g j) := by
    filter_upwards [eventually_gt_atTop 0] with N pos
    have hN : (0 : ℝ) < N := by positivity
    have h : AntitoneOn (fun x => g (x / N)) (Icc 0 (0 + (n * N : ℕ))) :=
      fun x _ y _ le => anti (by gcongr)
    have upper := h.sum_le_integral
    have lower := h.integral_le_sum
    have tel := Finset.sum_range_sub (fun k : ℕ => g (k / N)) (n * N)
    rw [intervalIntegral.integral_comp_div _ hN.ne'] at upper lower
    rw [Finset.sum_sub_distrib] at tel
    simp [pos.ne'] at upper lower tel
    rw [mem_Icc, le_div_iff₀ hN, div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (g n - g 0)).const_add (∫ j in 0..n, g j))
    tendsto_const_nhds (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

theorem Under.tendsto_logMass (ha : Under D a) :
    Tendsto (fun N => logMass (atDigits N a) / N) atTop (𝓝 (mass a)) := by
  obtain ⟨n, R, le, support⟩ := exists_step_bounds ha.isStep
  obtain ⟨C, -, bound⟩ := ha.bounded
  have below {j} (pos : 0 < j) (u) : a j u ≤ C * block (-R) R u := by
    rw [block_apply]
    split_ifs with h
    · simpa using bound j pos u
    · simp [ha.eq_zero (u := u) pos (by grind)]
  have top := (Regular.block (-R) R).integrable.const_mul C
  have int {j} (pos : 0 < j) : Integrable (a j) := top.mono' (ha.measurable j).aestronglyMeasurable
    (.of_forall fun u => (abs_of_nonneg (ha.nonneg j u)).trans_le (below pos u))
  let g (j : ℝ) := if 0 < j then ∫ u, a j u else ∫ u, C * block (-R) R u
  have anti : Antitone g := fun j j' h => by
    simp only [g]
    split_ifs with h' h₀
    exacts [integral_mono (int h') (int h₀) fun u => ha.antitone u h,
      integral_mono (int h') top (below h'), by linarith, le_rfl]
  have eq : mass a = ∫ j in 0..n, g j := by
    rw [← integral_Ioi_eq_interval n.cast_nonneg]
    · exact setIntegral_congr_fun measurableSet_Ioi fun j h => (if_pos h).symm
    · intro j lt
      have pos := n.cast_nonneg.trans_lt lt
      simp [g, pos, fun u => ha.eq_zero pos ((le u).trans_lt lt)]
  refine eq ▸ (tendsto_sum_of_antitone anti n).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N pos
  have hj (k : ℕ) : (0 : ℝ) < (k + 1) / N := by positivity
  rw [logMass, integral_logMeasure_eq_integral_sum_range (n := n * N)
    (ha.isCompactlySupported pos).integrable, ← Real.integral_mulHaar, Real.mulHaar,
    Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
  · simp only [g, hj, ha.atDigits_apply pos, Real.exp_pos, if_true, Real.log_exp]
    rw [integral_finsetSum _ fun k _ => int (hj k)]
  · exact fun k h μ => by simp [(ha.isSupportedIn le support pos).apply_eq_zero_of_le h]

theorem Under.tendsto_logInner (ha : Under D a) (hb : Under E b) :
    Tendsto (fun N => logInner (atDigits N a) (atDigits N b) / N) atTop (𝓝 (mass (a * b))) := by
  refine (ha.mul hb).tendsto_logMass.congr' ((eventually_gt_atTop 0).mono fun N pos => ?_)
  simp only [logMass, logInner, (ha.mul hb).atDigits_apply pos, ha.atDigits_apply pos,
    hb.atDigits_apply pos, ite_zero_mul_ite_zero, and_self, Pi.mul_apply]

theorem Under.mass_add (ha : Under D a) (hb : Under D b) : mass (a + b) = mass a + mass b := by
  refine tendsto_nhds_unique_of_eventuallyEq (ha.add hb).tendsto_logMass
    (ha.tendsto_logMass.add hb.tendsto_logMass) ((eventually_gt_atTop 0).mono fun N pos => ?_)
  simp only [← add_div, ha.atDigits_add hb pos]
  exact congrArg (· / _) (integral_add (ha.isCompactlySupported pos).integrable
    (hb.isCompactlySupported pos).integrable)

theorem mass_smul (c : ℝ) (a : ℝ → ℝ → ℝ) : mass (c • a) = c * mass a := by
  simp [mass, integral_const_mul]

theorem mass_congr (h : ∀ j > 0, ∀ u, a j u = b j u) : mass a = mass b :=
  setIntegral_congr_fun measurableSet_Ioi fun j pos => by simp only [h j pos]

theorem mass_count (hD : IsStep D) (nonneg : 0 ≤ D) : mass (count D) = deg D := by
  rw [deg, hD.regular.integrable.integral_eq_integral_meas_le (.of_forall nonneg), mass]
  congr 1 with j
  rw [← integral_indicator_one (measurableSet_le measurable_const hD.regular.measurable)]
  simp [count, Set.indicator_apply]

theorem Under.mass_mul_count (ha : Under D a) : mass (a * count D) = mass a :=
  mass_congr fun j pos u => by
    by_cases h : j ≤ D u
    · simp [count, h]
    · simp [ha.eq_zero pos (not_le.1 h)]

end FontaineMazurTheory.Gaussian
