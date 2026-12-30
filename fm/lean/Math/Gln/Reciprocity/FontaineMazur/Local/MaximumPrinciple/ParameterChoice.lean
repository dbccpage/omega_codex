import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Divisors
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamilySections

noncomputable section

open MeasureTheory Set Real Filter

namespace FontaineMazurTheory.Local.Principle

theorem IsAnalytic.ratio {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
    {ε M : ℝ} {y : Pt K → RealFiltration G.Sub} (h : IsAnalytic T g ε M y) :
    0 < M ∧ 0 < ε / M ∧ ε / M ≤ 1 / 2 ∧ ε / M ≤ ε ∧ M * (ε / M) = ε := by
  have M2 := h.two_le
  have ε0 := h.isRegular.pos
  exact ⟨by positivity, by positivity, by gcongr; exact h.le_one, div_le_self ε0.le (by linarith), by field_simp⟩

theorem exists_sections : ∃ k : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ}
    {g : Gauge K} {ε M : ℝ} {y : Pt K → RealFiltration G.Sub}, IsAnalytic T g ε M y → (ε / M) ^ k ≤ (ε / M) ^ 2 / 2 ∧
    ∃ S, HasMeasures T g S ∧ HasFarSections T g S y (40 * ε) (60 * M) ((ε / M) ^ 2) ((ε / M) ^ k) ∧
      ∃ u₀ : ℝ, ∀ x x' : Pt K, u₀ ≤ x.u → g.dist x x' ≤ (ε / M) ^ k → dist (y x) (y x') ≤ 40 * ε := by
  obtain ⟨c, c1, far⟩ := exists_hasFarSections
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c one_lt_two
  refine ⟨k + 8, fun {K _ _ Λ G T g ε M y} h => ?_⟩
  obtain ⟨M0, q0, half, le, eq⟩ := h.ratio
  obtain ⟨C, N, bounded, hS⟩ := h.curves
  obtain ⟨u₀, continuous⟩ := h.isRegular.continuous
  generalize ε / M = q at *
  have q1 : q ≤ 1 := by linarith
  have Mq := eq.trans_le h.le_one
  refine ⟨(pow_le_pow_of_le_one q0.le q1 (by omega : 3 ≤ k + 8)).trans (by nlinarith [sq_nonneg q]), _, hS,
    far bounded h.doubling h.isRegular h.le_one (pow_le_one₀ q0.le q1) (by positivity) ?_, u₀, fun x x' hx near =>
    (continuous x x' hx (near.trans ((pow_le_of_le_one q0.le q1 (by omega)).trans ?_))).trans (by linarith)⟩
  · calc _ ≤ (2 * q) ^ k * (M * q) ^ 5 * (q * q ^ 2) := by grw [hk]; apply le_of_eq; ring
      _ ≤ 1 ^ k * 1 ^ 5 * (ε * q ^ 2) := by gcongr; linarith
      _ = _ := by simp
  · rwa [← one_div, le_div_iff₀' M0]

theorem eventually_bridges : ∀ᶠ C : ℕ in atTop, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {T : Sites K Λ} {g : Gauge K} {ε M δ δ' : ℝ} {y : Pt K → RealFiltration G.Sub} {𝒱 : Set T.Place} {J : Subgroup K}
    {x z : Pt K}, IsBand 𝒱 → 0 < δ → δ ≤ δ' → IsAnalytic T g ε M y → IsMove T g 𝒱 J x z ((ε / M) ^ C) δ δ' →
    ∀ᶠ l in atTop, Bridges ((exp l * δ') • T.depth 𝒱) ((exp l * δ) • T.depth 𝒱) (2 * (40 * ε) / (60 * M)) (2 * (40 * ε))
      ((fun j => y (⟨l, j⟩ * z)) '' (J : Set K)) ((fun j => y (⟨l, j⟩ * x)) '' (J : Set K)) := by
  obtain ⟨k, sections⟩ := exists_sections
  filter_upwards [eventually_ge_atTop (k + 22)] with C hC
  intro K _ _ Λ G T g ε M δ δ' y 𝒱 J x z band δ0 deeper h move
  obtain ⟨small, S, hS, far, continuous⟩ := sections h
  obtain ⟨M0, q0, half, le, eq⟩ := h.ratio
  generalize ε / M = q at *
  have ε0 := h.isRegular.pos
  have Mq := eq.trans_le h.le_one
  have quarter : q ^ 2 ≤ 1 / 4 := by nlinarith
  refine move.bridges hS band far continuous h.doubling h.isRegular.one_le (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith [h.two_le]) ?_ δ0 deeper ?_
  · rw [show 9 * q ^ 2 * (60 * M) = 540 * (M * q) * q by ring, eq]; nlinarith
  grw [pow_le_pow_of_le_one q0.le (by linarith) hC]
  calc _ = 234240 * q ^ 18 * (M * q) ^ 2 * (q ^ 2 / (60 * M) * q ^ k) := by field_simp; ring
    _ ≤ 1 * (q ^ 2 / (60 * M) * q ^ k) := by gcongr; grw [Mq, half]; norm_num
    _ = _ := one_mul _

open Registers in
theorem Bridges.points {Λ : DepthSpace} {G : Ground Λ} [Registers G] {δ δ' : Λ} {ω ε : ℝ} {ι Ω : Type} [Finite Ω] [Nonempty Ω]
    {z x : ι → Point G Ω} {J : Set ι} (h : Bridges δ' δ ω ε ((fun j => (z j).filt) '' J) ((fun j => (x j).filt) '' J)) :
    Bridges δ' δ ω ε (Point.filt '' (z '' J)) (Point.filt '' (x '' J)) := by
  rwa [image_image, image_image]

end FontaineMazurTheory.Local.Principle
