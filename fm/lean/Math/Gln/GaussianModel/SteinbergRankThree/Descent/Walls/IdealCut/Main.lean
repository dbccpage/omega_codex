import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.MeanWall
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.ExponentialMoments.Main

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Filter Topology

theorem exists_cut_wall : ∃ c : ℝ, ∀ {K F : RankTwoForms.Ground} {e : K.Hom F} {X} {μ M ω ε : ℝ} {ζ β γ : F.S.SystemClass₂}, Wall e μ X → 0 < M → 0 < ω → 0 < ε →
    Nef ζ → ζ ≼ M • (1, 0) → Nef β → 0 < dot β β → Nef γ → β + ζ + ω • (1, 0) ≼ F.S.cls X → ∃ k > (0 : ℝ), ∃ Y,
      MeanWall e (k * (μ - 2 * M + c * (2 * M ^ 2 - dot ζ ζ) / M + ε)) Y ∧
        k * (dot γ β - ε) ≤ dot γ (F.S.cls Y) ∧ k ^ 2 * (dot β β - ε) ≤ dot (F.S.cls Y) (F.S.cls Y) := by
  obtain ⟨c, blade⟩ := settled_blade
  refine ⟨c, fun {K F e X μ M ω ε ζ β γ} wall m0 p e0 nz le nb v0 ng room => ?_⟩
  obtain ⟨Z, z, tz⟩ := nz.exists_tendsto
  obtain ⟨L, l, tl⟩ := nb.exists_tendsto
  obtain ⟨G, g, tg⟩ := ng.exists_tendsto
  have dz := tendsto_iff_dist_tendsto_zero.1 tz
  have tm := (dz.const_mul 4).const_add M
  rw [mul_zero, add_zero] at tm
  set ν := 2 * M - c * (2 * M ^ 2 - dot ζ ζ) / M - ε / 2 with hν
  rw [show μ - 2 * M + c * (2 * M ^ 2 - dot ζ ζ) / M + ε = μ - ν + ε / 2 by rw [hν]; ring]
  refine eventually_const (f := (atTop : Filter ℕ)).1 ?_
  filter_upwards [(tl.dot tl).eventually_const_lt v0, (tl.dot tl).eventually_const_le (sub_lt_self _ (half_pos e0)),
    ((tm.const_mul 2).sub (((((tm.pow 2).const_mul 2).sub (tz.dot tz)).const_mul c).div tm m0.ne')).eventually_const_lt (sub_lt_self _ (half_pos e0)),
    (dz.add (tendsto_iff_dist_tendsto_zero.1 tl)).eventually_le_const (u := ω / 8) (by simpa),
    ((tg.dot tl).sub (((tendsto_iff_dist_tendsto_zero.1 tg).const_mul 4).mul_const (μ - ν + ε / 2))).eventually_const_le (u := dot γ β - ε / 2) (by simpa)]
    with n pos large lt near product
  obtain ⟨t, t0, b⟩ := blade e (z n) (by positivity) (le_of_dot_le fun α a => by grw [dot_le_of_near (β := ζ) a le_rfl, le.dot a]; simp; linarith) lt
  obtain ⟨k, k0, Y, mean, h₁, h₂⟩ := Cut.exists_cut_fixed wall (z n) (l n) (g n) (half_pos p) (le_of_dot_le fun α a => by
    grw [← room.dot a, dot_add_right, dot_add_right, dot_le_of_near (α := F.S.cls (Z n)) (β := ζ) a le_rfl, dot_le_of_near (α := F.S.cls (L n)) (β := β) a le_rfl]
    simp; linarith only [mul_le_mul_of_nonneg_right near (add_nonneg (a.fst_nonneg 0) (a.fst_nonneg 1))]) pos t0 (half_pos e0) b
  refine ⟨k, k0, Y, mean, ?_, by linarith only [h₂, mul_le_mul_of_nonneg_left large (sq_nonneg k)]⟩
  have h := dot_le_of_near (α := F.S.cls (G n)) (β := γ) (nef_cls Y) le_rfl
  grw [show (F.S.cls Y).1 0 + (F.S.cls Y).1 1 = dot (1, 0) (F.S.cls Y) by simp [add_comm], mean.degree_le.2, dot_comm, dot_comm _ γ] at h
  rw [hν] at product
  linarith only [h, h₁, mul_le_mul_of_nonneg_left product k0.le]

end SteinbergRankThree.Descent.Walls
