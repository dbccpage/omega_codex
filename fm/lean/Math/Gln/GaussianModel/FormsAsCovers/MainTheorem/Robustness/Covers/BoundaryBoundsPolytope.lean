import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.PolytopeHypotheses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.InteriorAlongRays
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Hodge Robustness.Inner Polytopes
open Grand.Limit (Divisors IsConvex)
open scoped Pointwise

variable {P P₀ : Type} [Divisors P] {n d d₀ : ℕ} [Grand.HasField n] [NeZero n] [Graph.Meets d₀ P₀] {X : Summit.Model P d} {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain n}
  (Θ : Thetas n) {π : (P₀ → ℝ) → P → ℝ}

theorem exists_offsets (h : IsShtukas X₀ χ) (f : X₀.Hom X π) {K x : ℝ} (K0 : 0 < K) (x0 : 0 < x) : ∃ ξ > (0 : ℝ), ∀ᶠ j in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X}
    {u W term idx}, IsPolar χ Θ π 𝒰 C j u W term idx → Slight 𝒰 C fun i => K • (π (Θ.Q χ (idx i)) - π (Θ.Q χ j)) + ξ • π (Θ.Q χ j) - x • (C i).e.1 := by
  obtain ⟨⟨B, B0, β, near, ray⟩, B', B'0, small⟩ := And.intro (exists_isRay Θ h f) (exists_slight Θ h f)
  obtain ⟨M, M0, low⟩ : ∃ M > 0, ∀ j, Low χ M (Θ.Q χ j) := ⟨max _ 1, lt_max_of_lt_right one_pos, fun j => h.generic.mono fun p g =>
    le_trans (by simpa only [one_smul] using Θ.hull_le (one_mem _) (Θ.subset 0 Θ.origin) g j) ((le_abs_self _).trans ((g.abs_divisor_le one_ne_zero (Θ.γ 0)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Blur.Hodge.height_nonneg ..))))⟩
  have y0 : 0 < x / (2 * K) := by positivity
  refine ⟨x / (2 * (M * B')), by positivity, ((ray _ y0).and small).mono fun j ⟨ray, small⟩ _ _ C _ _ _ idx s => ?_⟩
  have one := ((ray (min 1 (x / (2 * K) / B)) ⟨by positivity, min_le_left ..⟩ ((le_div_iff₀' B0).1 (min_le_right ..)) 0 (convex P₀).Convex.zero_mem le_rfl
    (.of_forall fun _ => mul_nonneg (by positivity) (Blur.Hodge.height_nonneg ..)) s).2 1 (mem_of_mem_nhds near) (one_mem _)).1.slight
  have two := small _ (mul_pos M0 B'0) _ (Θ.isHull h.units j).convex (Θ.Q_nonneg χ j) ((mul_div_cancel_right₀ M B'0.ne').symm ▸ low j) s
  refine ((one.smul K0.le).add (two.smul (x := x / (2 * (M * B'))) (by positivity))).le fun i p => ?_
  have a := (congrFun (map_sub f.isPull.linear ..) p).ge.trans (f.isPull.monotone (le_abs_self (Θ.Q χ (idx i) - Θ.Q χ j)) p)
  simp only [one_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.abs_apply, smul_eq_mul]
  exact (sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left a K0.le) (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))) _).trans_eq (by field_simp; ring)

end FormsAsCovers.Summit.Robustness.InteriorAlongRays
