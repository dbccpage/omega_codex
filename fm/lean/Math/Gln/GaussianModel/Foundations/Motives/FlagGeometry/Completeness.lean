import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Moments

namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : ℕ → Flag α}

theorem ae_summable (h : Summable fun n => dist (y n) (z n)) : ∀ᵐ t, Summable fun n => dist (y n t) (z n t) := by
  have i n := integrates_dist (y n) (z n)
  have m n := (i n).1.aemeasurable.ennreal_ofReal
  refine (ae_lt_top' (AEMeasurable.tsum m) ?_).mono fun t l => by simpa using ENNReal.summable_toReal l.ne
  rw [lintegral_tsum m]; convert h.tsum_ofReal_ne_top with n
  rw [← (i n).2, ofReal_integral_eq_lintegral_ofReal (i n).1 (.of_forall (by simp))]

theorem exists_ae_tendsto {C : Set (Flag α)} {z : Flag α} (h : z ∈ closure C) :
    ∃ y : ℕ → Flag α, (∀ n, y n ∈ C) ∧ ∀ᵐ t, Tendsto (y · t) atTop (𝓝 (z t)) := by
  choose y m d using fun n : ℕ => Metric.mem_closure_iff.1 h ((1 / 2) ^ n) (by positivity)
  exact ⟨y, m, (ae_summable (y := y) (z := fun _ => z) (summable_geometric_two.of_nonneg_of_le (by simp) fun n => dist_comm z _ ▸ (d n).le)).mono
    fun t s => tendsto_iff_dist_tendsto_zero.2 s.tendsto_atTop_zero⟩

variable [CompleteSpace α]

theorem exists_tendsto_of_summable {C : ℝ} (s : Summable fun n => dist (y n) (y (n + 1))) (b : ∀ n, ‖y n‖ ≤ C) : ∃ z, Tendsto y atTop (𝓝 z) := by
  have : Nonempty α := ⟨⊥⟩
  let X t := limUnder atTop (y · t)
  let G := {t | Tendsto (y · t) atTop (𝓝 (X t))}
  have ae : ∀ᵐ t, t ∈ G := (ae_summable s).mono fun t s => (cauchySeq_of_summable_dist (f := (y · t)) s).tendsto_limUnder
  let Y t := lub fun s : {s ∈ G | t ≤ s} => X s
  have anti : Antitone Y := fun s t l => lub_le fun u => le_lub (fun s : {u ∈ G | s ≤ u} => X s) ⟨u, u.2.1, l.trans u.2.2⟩
  have lim : ∀ᵐ t, Tendsto (y · t) atTop (𝓝 (Y t)) := ae.mono fun t m => by
    rwa [show Y t = X t from le_antisymm (lub_le fun s => le_of_tendsto_of_tendsto' s.2.1 m fun n => (y n).step_le s.2.2)
      (le_lub (fun s : {s ∈ G | t ≤ s} => X s) ⟨t, m, le_rfl⟩)]
  have mono {Y : ℝ → α} (h : Antitone Y) : Antitone (tails Y) := fun s t l =>
    add_le_add (rk_mono (h l)) (sub_le_sub_left (rk_mono (h (neg_le_neg l))) _)
  choose u hu m using fun k : ℕ => (Measure.dense_of_ae (lim.and ((Measure.measurePreserving_neg _).quasiMeasurePreserving.ae lim))).exists_between
    (lt_add_one (k : ℝ))
  have S : Summable fun k : ℕ => k * tails Y (u k) := summable_of_sum_range_le (c := C ^ 2) (fun k => mul_nonneg (by simp) (tails_nonneg ..)) fun N => by
    refine le_of_tendsto' (tendsto_finsetSum _ fun (k : ℕ) _ => ((tendsto_rk (hu k).1).add ((tendsto_rk (hu k).2).const_sub _)).const_mul (k : ℝ)) fun n => ?_
    refine le_trans ?_ ((sum_tails_le (y n) N).trans (pow_le_pow_left₀ (by simp) (b n) 2))
    rw [Finset.sum_range_succ]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mono (y n).antitone (m k).1.le) (by simp))
      (mul_nonneg (by simp) (tails_nonneg ..))
  have T : Tame Y := ⟨anti, (summable_nat_add_iff 1).1 <| (S.mul_left 2).of_norm_bounded_eventually_nat <| (eventually_ge_atTop 1).mono fun k l => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tails_nonneg ..)), ← mul_assoc]
    exact mul_le_mul (by norm_cast; omega) (mono anti (by simpa using (m k).2.le)) (tails_nonneg ..) (by positivity)⟩
  refine ⟨reg Y T, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff.1 (cauchySeq_of_summable_dist s) ε p
  have e (y z : Flag α) : ENNReal.ofReal (dist y z) = ∫⁻ t, edist (y t) (z t) := by
    rw [← (integrates_dist y z).2, ofReal_integral_eq_lintegral_ofReal (integrates_dist y z).1 (.of_forall (by simp))]; simp only [edist_dist]
  filter_upwards [eventually_ge_atTop N] with n l
  rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff p.le, e]
  calc _ = ∫⁻ t, liminf (fun m => edist (y n t) (y m t)) atTop := lintegral_congr_ae <| by
        filter_upwards [lim, reg_ae T] with t l e using e ▸ (tendsto_const_nhds.edist l).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le' fun m => by simpa only [edist_dist] using (integrates_dist (y n) (y m)).1.aemeasurable.ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono fun m k => e .. ▸ ENNReal.ofReal_le_ofReal (h n l m k).le).frequently

theorem exists_tendsto_of_cauchy {C : ℝ} (c : CauchySeq y) (b : ∀ n, ‖y n‖ ≤ C) : ∃ z, Tendsto y atTop (𝓝 z) := by
  obtain ⟨f, m, s⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq y c
  obtain ⟨z, t⟩ := exists_tendsto_of_summable (y := y ∘ f) (s.congr fun _ => dist_comm ..) fun _ => b _
  exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq c m.tendsto_atTop t⟩

instance : CompleteSpace (Sq α) := Metric.complete_of_cauchySeq_tendsto fun y c => by
  obtain ⟨C, b⟩ := c.isBounded_range.subset_closedBall ⟨0⟩
  obtain ⟨z, t⟩ := exists_tendsto_of_cauchy (C := C) (Sq.lipschitz_val.cauchySeq_comp c) fun n => by simpa using b ⟨n, rfl⟩
  refine ⟨⟨z⟩, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff.1 c ε p
  exact (eventually_ge_atTop N).mono fun n l => d2_le_of_tendsto tendsto_const_nhds t ((eventually_ge_atTop N).mono fun m k => (h n l m k).le)

theorem exists_converges (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, d2 (y n) (y N) < ε) : ∃ z, Converges y atTop z :=
  let ⟨z, t⟩ := cauchySeq_tendsto_of_complete ((Metric.cauchySeq_iff' (u := fun n => Sq.mk (y n))).2 h); ⟨z.1, converges_iff.2 t⟩

theorem exists_converges_of_summable {e : ℕ → ℝ} (s : Summable e) (h : ∀ n, d2 (y n) (y (n + 1)) ≤ e n) :
    ∃ z, Converges y atTop z ∧ ∀ n, d2 (y n) z ≤ ∑' m, e (n + m) :=
  let ⟨z, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (f := fun n => Sq.mk (y n)) e h s)
  ⟨z.1, converges_iff.2 t, dist_le_tsum_of_dist_le_of_tendsto (f := fun n => Sq.mk (y n)) e h s t⟩

end GaussianFoundations.Flag
