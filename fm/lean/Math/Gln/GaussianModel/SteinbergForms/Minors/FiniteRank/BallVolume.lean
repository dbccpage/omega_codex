import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.FiniteRankApproximation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section
namespace SteinbergForms.Minors
open MeasureTheory Filter Topology Real Set
open scoped ENNReal Pointwise

variable {G A : Type} [Group G] [NormedRing A] (ρ : G →* A)

def reachOf (g : G) : ℝ := ‖ρ g - 1‖ ⊔ ‖ρ g⁻¹ - 1‖

def length (g : G) : ℝ := log (1 + reachOf ρ g)

theorem reachOf_nonneg (g) : 0 ≤ reachOf ρ g := le_sup_of_le_left (norm_nonneg _)

theorem exp_length (g) : exp (length ρ g) = 1 + reachOf ρ g := exp_log (by linarith [reachOf_nonneg ρ g])

theorem length_nonneg (g) : 0 ≤ length ρ g := log_nonneg (by simp [reachOf_nonneg])

@[simp] theorem length_one : length ρ 1 = 0 := by simp [length, reachOf]

@[simp] theorem length_inv (g) : length ρ g⁻¹ = length ρ g := by simp [length, reachOf, max_comm]

theorem abs_length_sub (b g) : |length ρ (b * g) - length ρ g| ≤ length ρ b := by
  have k (a b) : ‖ρ (a * b) - 1‖ ≤ reachOf ρ a * reachOf ρ b + reachOf ρ a + reachOf ρ b := by
    rw [show ρ (a * b) - 1 = (ρ a - 1) * (ρ b - 1) + (ρ a - 1) + (ρ b - 1) by rw [map_mul]; noncomm_ring]
    exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le le_sup_left le_sup_left) le_sup_left) le_sup_left
  have l (a b) : length ρ (a * b) ≤ length ρ a + length ρ b := by
    have i (g) : reachOf ρ g⁻¹ = reachOf ρ g := by simp [reachOf, max_comm]
    have : reachOf ρ (a * b) ≤ _ := max_le (k a b) (by grw [mul_inv_rev, k, i, i]; linarith)
    rw [← exp_le_exp, exp_add, exp_length, exp_length, exp_length]; linarith
  have := l b⁻¹ (b * g)
  rw [inv_mul_cancel_left, length_inv] at this
  exact abs_le.2 ⟨by linarith, by linarith [l b g]⟩

theorem continuous_length [TopologicalSpace G] [ContinuousInv G] (h : Continuous ρ) : Continuous (length ρ) :=
  .log (by unfold reachOf; fun_prop) fun g => by linarith [reachOf_nonneg ρ g]

variable [NormOneClass A]

theorem norm_le_exp (g) : ‖ρ g‖ ≤ exp (length ρ g) := by grw [exp_length, norm_le_insert' _ 1, norm_one, reachOf, ← le_sup_left]

variable [NormedAlgebra ℝ A] [ProperSpace A] [TopologicalSpace G] [IsTopologicalGroup G] [MeasureSpace G] [BorelSpace G]
  [(volume : Measure G).IsHaarMeasure] (O : OpenSubgroup G)

def lengthBall (r : ℝ) : Set G := {g | g ∈ O ∧ length ρ g ≤ r}

theorem exists_growth : ∃ N : ℕ, ∀ p q : ℕ, volume (lengthBall ρ O p) ≤ N ^ (p + q + 1) * volume (lengthBall ρ O (2⁻¹ ^ q)) := by
  obtain ⟨t, -, cover⟩ := (isCompact_closedBall (0 : A) 2).elim_nhds_subcover _ fun x _ => Metric.closedBall_mem_nhds x one_pos
  refine ⟨(t.card + 1) ^ 4, fun p q => ?_⟩
  have big (g) (h : g ∈ lengthBall ρ O p) : ‖ρ g‖ ≤ 4 ^ p := by grw [norm_le_exp, h.2, ← exp_one_pow, exp_one_lt_three]; gcongr; norm_num
  obtain ⟨r, pos, e⟩ : ∃ r > (0 : ℝ), r * (4 * 4 ^ p) = 2⁻¹ ^ q := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have k (i : ℕ) (y) : volume {g ∈ lengthBall ρ O p | ‖ρ g - y‖ ≤ 2 ^ i * r} ≤ (t.card + 1) ^ i * volume (lengthBall ρ O (2⁻¹ ^ q)) := by
    induction i generalizing y with
    | zero =>
      simp only [pow_zero, one_mul]
      obtain z | ⟨a, u, v⟩ := eq_empty_or_nonempty {g ∈ lengthBall ρ O p | ‖ρ g - y‖ ≤ r}
      · simp [z]
      rw [← measure_preimage_mul _ a⁻¹ (lengthBall ρ O _)]
      refine measure_mono fun g h => ⟨mul_mem (inv_mem u.1) h.1.1, ?_⟩
      have l : ‖ρ (a⁻¹ * g) - 1‖ ≤ 4 ^ p * (r + r) := by
        simpa [mul_sub, ← map_mul] using norm_mul_le_of_le (big a⁻¹ ⟨inv_mem u.1, by simpa using u.2⟩) (norm_sub_le_of_le h.2 v)
      beta_reduce; generalize a⁻¹ * g = b at l
      have i := norm_sub_le_of_le (norm_mul_le (ρ b⁻¹ - 1) (1 - ρ b)) (le_refl ‖ρ b - 1‖)
      rw [show (ρ b⁻¹ - 1) * (1 - ρ b) - (ρ b - 1) = ρ b⁻¹ - 1 by simp [mul_sub, sub_mul, ← map_mul]; abel, norm_sub_rev 1] at i
      have one : (2⁻¹ : ℝ) ^ q ≤ 1 := pow_le_one₀ (by simp) (by norm_num)
      have : reachOf ρ b ≤ 2⁻¹ ^ q := max_le (by linarith [norm_nonneg (ρ b - 1)]) (by nlinarith [norm_nonneg (ρ b⁻¹ - 1)])
      linarith [add_one_le_exp (length ρ b), exp_length ρ b]
    | succ i h =>
      have s : 0 < 2 ^ i * r := by positivity
      rw [pow_succ', mul_assoc]; generalize 2 ^ i * r = c at s h
      refine (measure_mono (t := ⋃ x ∈ t, {g ∈ lengthBall ρ O p | ‖ρ g - (y + c • x)‖ ≤ c}) fun g m => ?_).trans ?_
      · obtain ⟨x, u, v⟩ := mem_iUnion₂.1 (@cover (c⁻¹ • (ρ g - y)) (by simpa [norm_smul, abs_of_pos s, inv_mul_le_iff₀' s] using m.2))
        refine mem_iUnion₂.2 ⟨x, u, m.1, ?_⟩
        rw [← sub_sub, ← smul_inv_smul₀ s.ne' (ρ g - y), ← smul_sub, norm_smul_of_nonneg s.le]; exact mul_le_of_le_one_right s.le (mem_closedBall_iff_norm.1 v)
      · grw [measure_biUnion_finset_le, Finset.sum_le_sum fun _ _ => h _, Finset.sum_const, nsmul_eq_mul, pow_succ', mul_assoc]; gcongr; simp
  refine (measure_mono fun g m => ?_).trans ((k (4 * p + q + 2) 0).trans (by push_cast; rw [← pow_mul]; gcongr ?_ * _; exact pow_le_pow_right₀ (by simp) (by omega)))
  refine ⟨m, (sub_zero (ρ g)).symm ▸ (big g m).trans_eq ?_⟩
  rw [eq_div_of_mul_eq (by positivity) e, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, inv_pow]; field_simp; ring

theorem exists_gauge (cont : Continuous ρ) (compact : ∀ r, IsCompact (lengthBall ρ O r)) {r : ℝ} (pos : 0 < r) :
    ∃ w : Gauge G, w.weight.support ⊆ O ∧ w.bump = (O : Set G).indicator fun g => (r - length ρ g) ⊔ 0 := by
  classical
  obtain ⟨N, vol⟩ := exists_growth ρ O
  have c := continuous_length ρ cont
  have meas (r) : MeasurableSet (lengthBall ρ O r) := O.isOpen.measurableSet.inter (c.measurable measurableSet_Iic)
  obtain ⟨k, big⟩ := ((tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).eventually_gt_atTop N).exists
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  let ω := (O : Set G).indicator fun g => exp (-(2 ^ k * length ρ g))
  have m : Measurable ω := .indicator (by fun_prop) O.isOpen.measurableSet
  have small {j b} (h : b ∈ lengthBall ρ O (2⁻¹ ^ (2 * j + k + 1))) : 2 * (2 ^ k * length ρ b) ≤ 4⁻¹ ^ j ∧ (4⁻¹ : ℝ) ^ j ≤ 1 :=
    ⟨by grw [h.2, pow_succ, pow_add, pow_mul]; simp only [inv_pow]; field_simp; norm_num, pow_le_one₀ (by simp) (by norm_num)⟩
  have low {g} (o : g ∈ O) (l : length ρ g ≤ r + 1) : 1 ≤ exp (2 ^ k * (r + 1)) ^ 2 * ω g ^ 2 := by
    rw [← mul_pow]; exact one_le_pow₀ (by simpa [ω, o, ← exp_add])
  refine ⟨⟨ω, _, fun j => lengthBall ρ O (2⁻¹ ^ (2 * j + k + 1)), (r + 1) * exp (2 ^ k * (r + 1)) ^ 2, m, ?_, .indicator (by fun_prop) O.isOpen.measurableSet,
    fun _ => meas _, fun _ => by ext; simp [lengthBall], ⟨_, compact 1, fun j g h => ⟨h.1, h.2.trans (pow_le_one₀ (by simp) (by norm_num))⟩⟩,
    ?_, fun j b h g => ?_, fun g => ?_, fun j b h g => ?_⟩, support_indicator_subset, rfl⟩
  · refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).2 ?_⟩
    let θ := ENNReal.ofReal (exp (-2 ^ k))
    calc _ ≤ ∫⁻ g, ∑' p : ℕ, (lengthBall ρ O (p + 1 : ℕ)).indicator (fun _ => θ ^ p) g := lintegral_mono fun g => by
          by_cases o : g ∈ O
          swap; · simp [ω, o]
          refine le_trans ?_ (ENNReal.le_tsum ⌊length ρ g⌋₊)
          rw [indicator_of_mem (by exact ⟨o, (Nat.lt_succ_floor _).le⟩), ← ENNReal.ofReal_pow (exp_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by simp [ω, o, ← exp_nat_mul]; nlinarith [length_nonneg ρ g, Nat.floor_le (length_nonneg ρ g)])
      _ ≤ ∑' p : ℕ, (θ * N) ^ p * (N ^ 2 * volume (lengthBall ρ O (2⁻¹ ^ 0))) := by
          rw [lintegral_tsum fun _ => aemeasurable_const.indicator (meas _)]
          exact ENNReal.tsum_le_tsum fun p => by grw [lintegral_indicator_const (meas _), vol _ 0]; exact le_of_eq (by ring)
      _ < ⊤ := by
          rw [ENNReal.tsum_mul_right]
          refine ENNReal.mul_lt_top (tsum_geometric_lt_top.2 ?_) (ENNReal.mul_lt_top (by simp) (compact _).measure_lt_top)
          rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (exp_nonneg _), ENNReal.ofReal_lt_one, exp_neg, inv_mul_lt_one₀ (exp_pos _)]
  · have z : volume (lengthBall ρ O (1 : ℕ)) ≠ 0 := (Measure.measure_pos_of_mem_nhds _ (inter_mem O.mem_nhds_one ((c.tendsto 1).eventually_le_const (by simp)))).ne'
    obtain ⟨V, l⟩ := ENNReal.exists_nat_mul_gt z ENNReal.one_ne_top
    refine ⟨V * (N + 1) ^ (k + 3), fun j => (ENNReal.inv_le_iff_le_mul (by simp [(compact _).measure_ne_top, -Nat.cast_mul]) (by simp [(compact _).measure_ne_top])).2 ?_⟩
    refine l.le.trans ?_
    grw [vol 1 (2 * j + k + 1), ← mul_assoc, mul_comm]; gcongr; norm_cast
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.le_self_pow j.succ_ne_zero _) ((Nat.pow_le_pow_left N.le_succ _).trans (Nat.pow_le_pow_right N.succ_pos (by nlinarith)))
  · by_cases o : g ∈ O <;> simp only [ω, indicator_apply, SetLike.mem_coe, mul_mem_cancel_left h.1, o, ite_true, ite_false]
    swap; · simp
    have l : |2 ^ k * (length ρ (b * g) - length ρ g)| ≤ 2 ^ k * length ρ b := by grw [abs_mul, abs_length_sub]; simp
    grw [← (small h).1, ← l, ← abs_exp_sub_one_le (by linarith [small h]), ← abs_mul, sub_one_mul, ← exp_add]; ring_nf; rfl
  · by_cases o : g ∈ O
    swap; · simp [ω, o]
    rw [indicator_of_mem o, abs_of_nonneg le_sup_right]
    refine max_le ((le_total r (length ρ g)).elim (fun l => (sub_nonpos.2 l).trans (by positivity)) fun l => ?_) (by positivity)
    grw [mul_assoc, ← low o (by linarith)]; linarith [length_nonneg ρ g]
  · by_cases o : g ∈ O
    swap; · simp [ω, o, mul_mem_cancel_left h.1]
    have l : |length ρ (b * g) - length ρ g| ≤ 4⁻¹ ^ j := (abs_length_sub ..).trans (by nlinarith [(small h).1, length_nonneg ρ b])
    rw [indicator_of_mem o, indicator_of_mem (mul_mem h.1 o)]
    obtain u | u := le_total (length ρ (b * g)) (r + 1)
    · grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, l, mul_right_comm, mul_assoc (r + 1), ← low (mul_mem h.1 o) u]; simp [pos.le]
    · rw [max_eq_right (by linarith [abs_le.1 l, small h]), max_eq_right (by linarith), sub_self, abs_zero]; positivity

end SteinbergForms.Minors
