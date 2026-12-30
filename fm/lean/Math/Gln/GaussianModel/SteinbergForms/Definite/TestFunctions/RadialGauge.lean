import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.BallVolume

noncomputable section
namespace SteinbergForms.Definite.Tests
open MeasureTheory Filter Topology Real Set Minors
open scoped ENNReal Pointwise

variable {G A : Type} [Group G] [NormedRing A] (ρ : G →* A) [NormOneClass A] [NormedAlgebra ℝ A] [ProperSpace A] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasureSpace G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure] (O : OpenSubgroup G)

theorem exists_radial (cont : Continuous ρ) (compact : ∀ r, IsCompact (lengthBall ρ O r)) {r : ℝ} (pos : 0 < r) :
    ∃ (w : Gauge G) (ω : ℝ → ℝ) (t : ℕ → ℝ), (w.weight = (O : Set G).indicator fun g => ω (length ρ g)) ∧
      (∀ j, w.ball j = lengthBall ρ O (t j)) ∧ w.bump = (O : Set G).indicator fun g => (r - length ρ g) ⊔ 0 := by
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
    ?_, fun j b h g => ?_, fun g => ?_, fun j b h g => ?_⟩, fun x => exp (-(2 ^ k * x)), _, rfl, fun _ => rfl, rfl⟩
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

end SteinbergForms.Definite.Tests
