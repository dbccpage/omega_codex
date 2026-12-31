import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {G : ∀ n, Sys (Ω n)} {Y : ∀ n, (Ω n).Sub Unit} {α : 𝓕.Cl} {b v ε θ τ : ℝ}

theorem Subsheaf.slack_le_of_squares (y : 𝓕.Subsheaf Y) (p : 0 ≤ b) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) (b ^ 2)) (a : Nef α) (t : 0 < τ) :
    𝓕.slack α Y τ ≤ (gapConst * b * 𝓕.dot 𝓕.rulings α) ^ 2 / τ := by
  have : Nonempty {X // 𝓕.Subsheaf X} := ⟨⟨Y, y⟩⟩
  refine sub_le_comm.1 (le_ciInf fun X => ?_)
  have k := Move.sqrt_mul_le (gap_nonneg (𝓕 := 𝓕) X.1 Y) (sq_nonneg (gapConst * b * 𝓕.dot 𝓕.rulings α)) t
  rw [Real.sqrt_sq (mul_nonneg (mul_nonneg gapConst_pos.le p) a.total_nonneg)] at k
  linarith [numLe_add_rulings.1 (y.chern_le_of_squares p h X.2) α a]

theorem Subsheaf.le_corank_mul_hull_sub_of_squares_for_cost (y : 𝓕.Subsheaf Y) (p : 0 ≤ b) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) (b ^ 2)) (g : Growth.CoversLines 𝓕 G)
    (vol : 𝓕.vol (𝓕.cls G) = v) (v0 : 0 < v) (t : 0 < θ) (t1 : θ ≤ 1) :
    (1 - θ / 2) * (𝓕.dot (𝓕.cls G) (𝓕.chern Y) - (gapConst * b * 𝓕.dot 𝓕.rulings (𝓕.cls G)) ^ 2 / (2 * θ * v)) ≤
      𝓕.corank Y * (𝓕.hull (G * quot Y) ((1 + θ) ^ 2 * v) - v) :=
  (mul_le_mul_of_nonneg_left (sub_le_comm.1 (y.slack_le_of_squares p h (.cls G) (by positivity))) (by linarith)).trans (cost_trunc_cls_le_corank_mul_hull y.field g vol t.le t1)

theorem Subsheaf.exists_fixed_tame {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {Y : Ω.Sub Unit} (y : V.family.Subsheaf fun _ => Y) (e : 0 < ε) :
    ∃ X τ, V.family.Tames τ (fun _ => X) (fun _ => Y) ∧ dist X Y ≤ ε ∧ ‖(V.family.chern fun _ => X) - V.family.chern fun _ => Y‖ ≤ ε := by
  obtain ⟨δ, d, h⟩ := y.exists_length_le e
  obtain ⟨τ, t, big⟩ := exists_pos_lt_mul (lt_min d e) (V.family.dot V.family.rulings (V.family.chern fun _ => Y))
  obtain ⟨X, s, least⟩ := exists_fixed_trunc_eq V t.le Y
  have gap : V.family.gap (fun _ => X) (fun _ => Y) = dist X Y := lim_const ..
  have x : V.family.Tames τ (fun _ => X) fun _ => Y := ⟨t.le, s, gap ▸ least⟩
  have l := gap ▸ x.ht_le y
  have g := le_min_iff.1 (show dist X Y ≤ min δ ε from le_of_mul_le_mul_left (by linarith [(nef_chern (𝓕 := V.family) fun _ => X).total_nonneg]) t)
  exact ⟨X, τ, x, g.2, h _ s (gap ▸ g.1) (by linarith [mul_nonneg t.le (dist_nonneg (x := X) (y := Y))])⟩

end
end Maass.Varieties
