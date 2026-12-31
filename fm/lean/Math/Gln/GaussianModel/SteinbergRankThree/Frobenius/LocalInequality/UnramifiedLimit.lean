import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.Basic

namespace SteinbergRankThree.Frobenius.Graded
open Filter Topology Unif

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H ξ : C} (𝒦 : Graded ϖ M H)

theorem exists_norm_acts : ∃ c > 0, ∀ T : Multiset _, (∀ g ∈ T, g ∈ ϖ.K) → ∀ a, ‖𝒦.acts T a‖ ≤ T.card * (c * ‖a‖) := by
  obtain ⟨c, c0, le⟩ := 𝒦.le_norm
  obtain ⟨d, n⟩ := 𝒦.normal
  refine ⟨c * (2 * |d| + ‖H‖ + 1), by positivity, fun T m a => ?_⟩
  have k (a) : 𝒦.acts T a ≤ (c * ‖a‖ * T.card) • H := by simpa [𝒦.acts_H m, mul_smul] using 𝒦.acts_mono T (le a)
  have := n (𝒦.acts T a + (c * ‖a‖ * T.card) • H) (2 * (c * ‖a‖ * T.card)) (by simpa [neg_le_iff_add_nonneg'] using k (-a)) (by positivity)
    (by rw [two_mul, add_smul]; exact add_le_add (k a) le_rfl)
  grw [norm_le_add_norm_add _ ((c * ‖a‖ * T.card) • H), this, norm_smul, Real.norm_of_nonneg (by positivity)]
  have : 0 ≤ c * ‖a‖ * T.card := by positivity
  nlinarith [le_abs_self d]

theorem mem_closure_stable {S : Set ℝ} (fixed : ∀ k ∈ ϖ.K, 𝒦.act k ξ = ξ) (h : ξ ∈ closure {ξ | ∃ X, ∃ t ≥ (0 : ℝ), ∃ c ∈ S, t • 𝒦.cls X - c • H = ξ}) :
    ξ ∈ closure {ξ | ∃ X, Stable ϖ.K X ∧ ∃ t ≥ (0 : ℝ), ∃ c ∈ S, t • 𝒦.cls X - c • H = ξ} := Metric.mem_closure_iff.2 fun ε e => by
  obtain ⟨d, d0, le⟩ := 𝒦.exists_norm_acts
  obtain ⟨_, ⟨X, t, t0, c, s, rfl⟩, l⟩ := Metric.mem_closure_iff.1 h _ (div_pos e d0)
  obtain ⟨T, m, f⟩ := 𝒦.exists_stable le_rfl X
  have n : (0 : ℝ) < (1 ::ₘ T).card := by simp; positivity
  refine ⟨_, ⟨_, f, t / (1 ::ₘ T).card, by positivity, c, s, rfl⟩, lt_of_le_of_lt (le_of_mul_le_mul_left ?_ n) ((lt_div_iff₀' d0).1 l)⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_eq_of_le ?_ (le _ m _)
  rw [← norm_smul_of_nonneg n.le]; congr 1
  simp only [map_sub, map_smul, 𝒦.acts_H m, 𝒦.acts_eq fun g i => fixed g (m g i), cls_ap]
  match_scalars <;> field_simp

theorem nef_stable : H ∈ closure {ξ | ∃ X, Stable ϖ.K X ∧ ∃ t ≥ (0 : ℝ), t • 𝒦.cls X = ξ} := by
  simpa using 𝒦.mem_closure_stable (S := {0}) (ξ := H) (fun k m => by simp [scale_of_mem m]) (by simpa using 𝒦.nef)

theorem exists_ge : ∃ P, Stable ϖ.K P ∧ H ≤ 𝒦.cls P := by
  have c : Tendsto (fun a : C => (2 : ℝ) • a - H) (𝓝 H) (𝓝 H) := Continuous.tendsto' (by fun_prop) _ _ (by module)
  obtain ⟨_, l : 0 ≤ _, X, f, t, -, rfl⟩ := mem_closure_iff_nhds.1 𝒦.nef_stable _ (c.eventually 𝒦.interior)
  refine ⟨_, f.pow ⌈2 * t⌉₊, (sub_nonneg.1 l).trans ?_⟩
  rw [cls_pow, smul_smul]; exact smul_le_smul_of_nonneg_right (Nat.le_ceil _) (𝒦.nonneg _)

end SteinbergRankThree.Frobenius.Graded
