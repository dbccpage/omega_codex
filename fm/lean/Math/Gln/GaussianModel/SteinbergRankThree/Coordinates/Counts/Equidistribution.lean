import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.SiteSums

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology

variable [Datum]

theorem finite_sites {C : Set Addr} (h : IsCompact C) (m : ℕ) : {a : D | matL a ∈ matricesWithRowsInSubgroup m ∧ addr a ∈ C}.Finite := by
  simpa only [sub_zero] using Sums.finite h m 0

theorem eventually_exists_site {V : Set Addr} (h : V ∈ 𝓝 0) : ∀ᶠ m in atTop, ∀ c u, ∃ a : D, matL a - c ∈ matricesWithRowsInSubgroup m ∧ addr a - u ∈ V :=
  Sums.eventually_site h

private theorem tendsto_choose (f : Addr → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun m : ℕ => (∑ᶠ (a : D) (_ : matL a ∈ matricesWithRowsInSubgroup m), f (addr a)) / (ℓ : ℝ) ^ (9 * m)) atTop (𝓝 (Sums.exists_density.choose * ∫ u, f u)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (Sums.exists_density.choose_spec.2 f hf hs ε p).mono fun _ h => by
    simpa only [sub_zero, add_zero, Metric.mem_closedBall, Real.dist_eq] using h 0 0

private theorem density_eq : density = Sums.exists_density.choose := by
  obtain ⟨g, h, s, p, one⟩ := Sums.exists_bump (isCompact_singleton (x := 0))
  have pos : 0 < ∫ u, g u := h.integral_pos_of_hasCompactSupport_nonneg_nonzero s p (x := 0) (by simp [one 0 rfl])
  refine mul_right_cancel₀ pos.ne' (tendsto_nhds_unique ?_ (tendsto_choose g h s))
  unfold density
  exact Classical.epsilon_spec (p := fun c : ℝ => ∀ f : Addr → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun m : ℕ => (∑ᶠ (a : D) (_ : matL a ∈ matricesWithRowsInSubgroup m), f (addr a)) / (ℓ : ℝ) ^ (9 * m)) atTop (𝓝 (c * ∫ u, f u))) ⟨_, tendsto_choose⟩ g h s

theorem density_pos : 0 < density := density_eq ▸ Sums.exists_density.choose_spec.1

theorem eventually_sum_sites {f : Addr → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ c u,
    |(∑ᶠ (a : D) (_ : matL a - c ∈ matricesWithRowsInSubgroup m), f (addr a + u)) / (ℓ : ℝ) ^ (9 * m) - density * ∫ v, f v| ≤ ε :=
  density_eq ▸ Sums.exists_density.choose_spec.2 f hf hs ε hε

theorem tendsto_sum_sites {f : Addr → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun m : ℕ => (∑ᶠ (a : D) (_ : matL a ∈ matricesWithRowsInSubgroup m), f (addr a)) / (ℓ : ℝ) ^ (9 * m)) atTop (𝓝 (density * ∫ u, f u)) :=
  density_eq ▸ tendsto_choose f hf hs

end SteinbergRankThree.Coordinates
