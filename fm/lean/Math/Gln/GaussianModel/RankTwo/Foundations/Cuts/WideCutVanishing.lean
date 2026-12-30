import Gln.GaussianModel.RankTwo.Foundations.Cuts.Sum
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Hulls
variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {X Z R V : Samp K P} {w : Weight P} {a t x r ρ v ν ε : ℝ}

theorem HasCut.survivingShareLE_of_wide_cut (h : R.HasCut w V t r ε) (g : X.Generates w x ε) (kv : V.HasRank w v) (kz : Z.HasRank w ρ) (lt : a < t)
    (block : (1 - ε) * ν * (ρ * v * w.mass) ≤ (Z * V).hull w ν) (low : (1 - ε) * (a * v * ν) * (x * ρ * w.mass) ≤ (X * Z).hull w (a * v * ν))
    (high : (X * R * Z).hull w (2 * t * v * ν) ≤ (1 + ε) * ((a + t) * v * ν) * (x * r * ρ * w.mass)) (η : ℝ)
    (a0 : 0 ≤ a := by positivity) (v0 : 0 < v := by positivity) (ρ0 : 0 < ρ := by positivity) (ν0 : 0 < ν := by positivity) :
    X.SurvivingShareLE w V t (η * (x * v * w.mass)) (t / (t - a) * (η + 11 * ε) * (x * w.mass)) := by
  intro Y s c
  have ⟨⟨_, _, kr, _⟩, _, _, kx, _⟩ := And.intro h.generates g
  have := w.mass_nonneg; have := a0.trans_lt lt; have := c.pos; have gap := sub_pos.2 lt
  have ⟨_, R', s', c', g'⟩ := h
  have := c'.pos
  have ky := c.isPart.rankLE kx
  obtain ⟨C, C', A, _, Q, Q', S, q, q', b, b', e, e', k⟩ := ((c.mul_right kr).mul_right kz.le).sup ((c'.mul_left kx).mul_right kz.le)
  have := k.pos; have := Q.size_nonneg; have := Q'.size_nonneg
  have n := k.newton kv.le (t * v * ν) ν
  have split : (sampledSystem₂ C A).hull w (t * v * ν) + (sampledSystem₂ C' A).hull w (a * v * ν) ≤
      (sampledSystem₂ (C ⊔ C') A).hull w (t * v * ν) + a * v * ν * w (sampledSystem₂ C A).rank := by
    rw [hull_sampled C A w, hull_sampled C' A w, hull_sampled (C ⊔ C') A w, mean_rank_sampled]
    grw [← w.hull_add_quot (le_sup_left : C ≤ C ⊔ C') A, w.hull_le_quot_add C' C A, add_assoc]; gcongr; exact le_sup_right
  have side := ((isSub_sampled_of_le (A := A) (le_sup_right : C' ≤ C ⊔ C')).mul_right V).hull_le w ν0.le
  rw [e', mul_right_comm _ Q', q'.hull_mul] at side
  rw [e, e', q.hull_mul, q'.hull_mul, (HasRank.of_forall q).mean_mul, kz.mean_mul] at split
  have n₁ := h.newton kv.le (ky.mul kz.le) 0 ν
  have n₂ := ky.deficit_mul_le (Z * V) ν0.le
  have n₃ := g'.mul_hull_le (Λ := a * v * ν) (kx.mul kz.le)
  have n₄ := (g.mul g').mul_hull_le (kz.le.mul kv.le) ν0.le
  have n₅ : w (Y * R).rank ≤ w Y.rank * r := by rw [rank_mul']; exact kr.mean_mul_le Y.rank_nonneg
  simp only [deficit, ← mul_assoc _ Z V, ← mul_assoc _ X Z, ← mul_assoc _ Y Z, mul_comm R Y, mul_comm R' X, kv.mean_mul, kz.mean_mul, kz.mean_eq, hull_zero,
    zero_add] at n₁ n₂ n₃ n₄
  rw [show t * v * ν + t * v * ν = 2 * t * v * ν by ring, kv.mean_eq] at n
  have m₁ : t * v * ν * r * ρ * (Q.size * w Y.rank - 3 * ε * S * x * w.mass) ≤ Q.size * (Y * R * Z).hull w (t * v * ν) := by
    rw [← b]; linear_combination Q.size * (n₁ + r * t * (n₂ + s * x * block))
  have m₂ : S * (1 - 2 * ε) * (a * v * ν) * (x * r * ρ * w.mass) ≤ Q'.size * (X * R' * Z).hull w (a * v * ν) := by
    rw [← b']; linear_combination Q'.size * (n₃ + s' * r * low)
  have m₃ : S * (1 - 3 * ε) * (v * ν) * (x * r * ρ * w.mass) ≤ Q'.size * (X * R' * Z * V).hull w ν := by
    rw [← b']; linear_combination Q'.size * (n₄ + x * s' * r * block)
  have : 0 < Q.size := (mul_pos_iff_of_pos_left c.pos).1 (b ▸ k.pos)
  suffices (t - a) * w Y.rank ≤ s * t * (η + 11 * ε) * (x * w.mass) by refine le_of_mul_le_mul_left (this.trans_eq ?_) gap; field_simp
  refine le_of_mul_le_mul_left (a := Q.size * v * ν * r * ρ) ?_ (by positivity)
  subst b
  linear_combination n + split + t * (side + m₃) + m₁ + m₂ + s * Q.size * high + a * v * ν * ρ * Q.size * n₅ +
    3 * ε * s * Q.size * v * ν * x * r * ρ * w.mass * lt.le

end RankTwoForms.Samp
