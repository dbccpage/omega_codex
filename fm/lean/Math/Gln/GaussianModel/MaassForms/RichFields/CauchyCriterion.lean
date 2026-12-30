import Gln.GaussianModel.Foundations.Classes.Metric

namespace Maass
open GaussianFoundations Lin.Sub Filter Topology
variable {T : Type*} {l : Filter T} [l.NeBot]

section Metric
variable {α : Type*} [PseudoMetricSpace α] [CompleteSpace α]

theorem exists_tendsto_of_near {X : T → α} (h : ∀ ε > 0, ∃ A, ∀ᶠ t in l, dist (X t) A < ε) : ∃ A, Tendsto X l (𝓝 A) :=
  cauchy_map_iff_exists_tendsto.1 <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => by
    obtain ⟨A, h⟩ := h (ε / 2) (half_pos e)
    exact ⟨{B | dist B A < ε / 2}, h, fun B b C c => by linarith [dist_triangle_right B C A, b.out, c.out]⟩⟩

theorem exists_tendsto_of_dist_le_add {X : T → α} {e : T → ℝ} (z : Tendsto e l (𝓝 0)) (h : ∀ s t, dist (X s) (X t) ≤ e s + e t) :
    ∃ A, Tendsto X l (𝓝 A) ∧ ∀ t, dist (X t) A ≤ e t := by
  refine (exists_tendsto_of_near fun ε p => ?_).imp fun A a => ⟨a, fun s => ?_⟩
  · have z := z.eventually_lt_const (half_pos p)
    obtain ⟨s, a⟩ := z.exists
    exact ⟨X s, z.mono fun t b => by linarith [h t s]⟩
  · simpa using le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist a) (z.const_add (e s)) (h s)

theorem exists_tendsto_of_summable {X : ℕ → α} {e : ℕ → ℝ} (s : Summable e) (h : ∀ n, dist (X n) (X (n + 1)) ≤ e n) :
    ∃ A, Tendsto X atTop (𝓝 A) ∧ ∀ n, dist (X n) A ≤ ∑' m, e (n + m) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable e h s)).imp fun _ a => ⟨a, dist_le_tsum_of_dist_le_of_tendsto e h s a⟩

theorem exists_tendsto_of_geometric {X : ℕ → α} {C r : ℝ} (s : r < 1) (h : ∀ n, dist (X n) (X (n + 1)) ≤ C * r ^ n) :
    ∃ A, Tendsto X atTop (𝓝 A) ∧ ∀ n, dist (X n) A ≤ C * r ^ n / (1 - r) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C s h)).imp fun _ a => ⟨a, dist_le_of_le_geometric_of_tendsto r C s h a⟩

end Metric

theorem eventually_both_excesses {E : T → T → ℝ} {r : T → ℝ} {C : ℝ} (b : ∀ t, |r t| ≤ C) (swap : ∀ s t, E t s = E s t + r t - r s)
    (h : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, E s t < ε) (pos : ∀ s t, 0 ≤ E s t) (ε : ℝ) (e : 0 < ε) : ∃ s, ∀ᶠ t in l, E t s + E s t < ε := by
  have e : 0 < ε / 7 := by positivity
  have lo := eventually_lt_of_lt_liminf (sub_lt_self (liminf r l) e) (isBoundedUnder_of ⟨-C, fun t => (abs_le.1 (b t)).1⟩)
  have fr := frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le l fun t => (abs_le.1 (b t)).2) (lt_add_of_pos_right (liminf r l) e)
  obtain ⟨s, a, c⟩ := (lo.and (h _ e)).exists
  refine ⟨s, (c.and (h _ e)).mono fun t ⟨c, d⟩ => ?_⟩
  obtain ⟨u, x, y⟩ := (fr.and_eventually d).exists
  linarith [swap s t, swap t u, pos u t]

variable {L : Lin} [Ranked L] {ι : Type} [Finite ι] {X : T → L.Sub ι} {A : L.Sub ι}

theorem abs_rk_le_card (A : L.Sub ι) : |rk A| ≤ Nat.card ι := by rw [abs_of_nonneg (rk_nonneg A)]; exact rk_le_card A

omit [l.NeBot] in
theorem tendsto_iff_excess : Tendsto X l (𝓝 A) ↔ Tendsto (fun t => exc (X t) A) l (𝓝 0) ∧ Tendsto (fun t => exc A (X t)) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h => ⟨squeeze_zero (by simp) (fun _ => excess_le_dist₂ ..) h, squeeze_zero (by simp) (by simp [dist_eq_excess_add_excess]) h⟩,
    fun h => by simpa [dist_eq_excess_add_excess] using h.1.add h.2⟩

omit [l.NeBot] in
theorem tendsto_of_excess_left_of_rk (h : Tendsto (fun t => exc (X t) A) l (𝓝 0)) (r : Tendsto (fun t => rk (X t)) l (𝓝 (rk A))) : Tendsto X l (𝓝 A) :=
  tendsto_iff_excess.2 ⟨h, by simpa [← excess_swap₂] using (h.add_const (rk A)).sub r⟩

omit [l.NeBot] in
theorem tendsto_of_excess_right_of_rk (h : Tendsto (fun t => exc A (X t)) l (𝓝 0)) (r : Tendsto (fun t => rk (X t)) l (𝓝 (rk A))) : Tendsto X l (𝓝 A) :=
  tendsto_iff_excess.2 ⟨by simpa [← excess_swap₂] using (h.add r).sub_const (rk A), h⟩

variable [Complete L]

theorem exists_tendsto_of_nearly_increasing (h : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, exc (X s) (X t) < ε) : ∃ A, Tendsto X l (𝓝 A) :=
  exists_tendsto_of_near fun ε e =>
    let ⟨s, h⟩ := eventually_both_excesses (fun t => abs_rk_le_card (X t)) (fun _ _ => excess_swap₂ ..) h (by simp) ε e
    ⟨X s, h⟩

theorem exists_tendsto_of_nearly_decreasing (h : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, exc (X t) (X s) < ε) : ∃ A, Tendsto X l (𝓝 A) :=
  exists_tendsto_of_near fun ε e => by
    obtain ⟨s, h⟩ := eventually_both_excesses (r := fun t => -rk (X t)) (fun t => (abs_neg _).trans_le (abs_rk_le_card (X t)))
      (fun s t => by linarith [excess_swap₂ (X s) (X t)]) h (by simp) ε e
    exact ⟨X s, h.mono fun t h => by rwa [dist_comm]⟩

end Maass
