import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.ProductCover
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth.SubsystemGrowth
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth.HullProductBound

namespace SteinbergRankThree.Descent.Pads.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Surface

variable {G : HaarGroup} (B : Base G) {X : Sys B.Ω} {w η θ ε Λ : ℝ}

export Compare (isTame)

theorem eventually_width (w : ℝ) (t : 0 < θ) : ∀ᶠ p in B.V.pads w, B.V.Width p.1 (w + θ) := Var.eventually_pads.2 fun T m e => by
  filter_upwards [B.v.tower.thin_fits m, (B.v.tower.tendsto_width w).eventually_le_const (lt_add_of_pos_right w t)] with α f l
  exact f.width.mono (e ▸ l)

theorem eventually_hull_le_sq (x : B.V.Width X w) (l : 0 ≤ Λ) (t : 0 < θ) : ∀ᶠ o in B.V.pads θ,
    (o.1 * X).hull B.V.const (o.2 * Λ) ≤ o.2 * ((θ + w) ^ 2 + θ + θ * Λ) := Var.eventually_pads.2 fun T m e => by
  filter_upwards [Var.Width.hull_le B.v.tower.small t x t, B.v.tower.level.thin_ne_zero] with β h z
  rw [one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀' (Divisor.area_pos.2 z)]
  exact h T m e Λ l

theorem eventually_hull_mul_le (x : X.Over B.V.const B.V.field) (w0 : 0 < w) (η0 : 0 < η) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ p in B.V.pads w, ∀ᶠ q in B.V.pads η, (q.1 * (p.1 * X)).hull B.V.const (q.2 * Λ) / q.2 ≤
      ((1 + η / w) ^ 2 + η / w) * ((p.1 * X).hull B.V.const (p.2 * Λ) / p.2) + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) ((2 * Λ + X.size / X.rank) * (2 * ((1 + η / w) ^ 2 / (η / w) + 1)))
  obtain ⟨θ, t, near⟩ := (((show Continuous fun θ : ℝ => (θ + (w + θ + (η + θ))) ^ 2 + θ + θ * ((w + η) ^ 2 + 1) by fun_prop).tendsto
    0).eventually_le_const (u := (w + η) ^ 2 + δ) (by simpa)).exists_gt
  filter_upwards [eventually_grow (isTame B) B.v.tower.isSharp w0 η0 t d, eventually_width B w t, B.V.pad_over w0] with p grow a ⟨op, p0⟩
  filter_upwards [grow, eventually_width B η t, B.V.pad_over η0, B.v.tower.isSharp.eventually_hull_le (isTame B) (op.mul x) η0 t l (half_pos e)]
    with q grow b ⟨oq, _⟩ le
  have := B.V.pads_neBot t
  obtain ⟨o, grow, le, ⟨oo, o0⟩, few⟩ := (grow.and (le.and ((B.V.pad_over t).and
    (eventually_hull_le_sq B (B.V.width_mul a b) (Λ := (w + η) ^ 2 + 1) (by positivity) t)))).exists
  grw [near, mul_left_comm] at few
  have h := hull_mul_le B.V.polarised_const_rich op.top (oo.mul oq).top x.top p0 o0 (one_le_pow₀ (le_add_of_nonneg_right (div_pos η0 w0).le)) (div_pos η0 w0) l
    (sq_nonneg _) few grow
  rw [mul_assoc o.1] at h
  linarith

end SteinbergRankThree.Descent.Pads.Thin
