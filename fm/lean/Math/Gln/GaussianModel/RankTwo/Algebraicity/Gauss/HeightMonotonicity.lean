import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.TruncatedHeightLoad
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.LoadTests
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HullsDetermineHeights

namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf

variable {F : Ground}

theorem Rises.subsheaf' {A A' : Ground} {f : F.Hom A} {f' : F.Hom A'} {y y'} (h : Rises 0 f f' y y') : A'.S.V.Subsheaf (ulim _ y') := by
  refine ⟨h.field, fun i => ((Change.ht_le_iff (c := ht ((A.S.V.height i).emb (ulim _ y)))).2 fun n => ?_).1⟩
  obtain ⟨x, l⟩ := exists_gt (n : ℝ)
  have p := n.cast_nonneg.trans_lt l
  have t {A : Ground} (f : F.Hom A) {Y} (y : A.S.V.field Y) :
      Tendsto (fun b => stable f 1 (Function.update (fun _ => b) i x) ((x + x) * b) Y / b - x * (1 - rk Y)) atTop (𝓝 (tiltHt x ((A.S.V.height i).emb Y))) := by
    convert A.S.tendsto_hull i y p p.le using 2
    · simp only [stable, lift, Fun.sys, Sys.map_one, one_mul]; ring
    · simp only [tiltHt, dist_eq_excess_add_excess, mul_add, add_assoc]
  refine (tiltHt_mono n.cast_nonneg l.le _).trans ((le_of_tendsto_of_tendsto (t f' h.field) (t f h.subsheaf.1) ?_).trans (tiltHt_le_ht p.le (h.subsheaf.2 i)))
  filter_upwards [eventually_gt_atTop 0] with b b0
  gcongr
  · simpa using h.stable_le (a := Function.update (fun _ => b) i x) (Λ := (x + x) * b) le_rfl .one (fun j => by rw [Function.update_apply]; positivity) (by positivity)
  · simpa using h.rk_le

theorem exists_trunc_le {α : F.S.SystemClass₂} (a : Nef α) {ε : ℝ} (e : 0 < ε) : ∃ C ≥ 0, ∀ η > 0, ∀ᶠ u in atTop,
    ∀ {A A' : Ground} {f : F.Hom A} {f' : F.Hom A'} {y y'}, Rises η f f' y y' →
      A'.S.trunc (f'.cl α) u (ulim _ y') ≤ dot (f.cl α) (A.S.poles (ulim _ y)) + ε * ‖A.S.poles (ulim _ y)‖ + C * η * u := by
  obtain ⟨C, c, h⟩ := exists_meter a e
  refine ⟨C + 2, by positivity, fun η p => (h η p).mono fun u ⟨m, n, h⟩ A A' f f' y y' r => ?_⟩
  have := m.c_nonneg; have := m.c'_nonneg
  unfold TruncatedHeightData.norm TruncatedHeightData.val at *
  linear_combination (h f' _).1 r.field + (h f _).2 r.subsheaf + m.c * r.stable_le p.le m.isOver m.a_pos m.Λ_pos + m.c' * r.rk_le + η * n

end RankTwoForms.Algebraicity₂.Gauss
