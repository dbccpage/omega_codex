import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Defs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main

namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Maass Filter

theorem isTame {G : HaarGroup} (B : Base G) : B.V.IsTame := fun X o δ d => by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 o
  obtain ⟨D, -, near, f⟩ := B.v.tower.exists_finite a (lt_min p (show 0 < exc N A * δ / 4 by positivity))
  rw [lt_min_iff, dist_eq_excess_add_excess] at near
  replace f : B.V.Finite _ := f N n (by linarith [excess_triangle₄ N D A, exc_nonneg A D])
  obtain ⟨C, h⟩ := f.covered _ (half_pos d)
  obtain ⟨j, h⟩ := ((tendsto_add_atTop_nat 1).eventually h).exists
  replace h : B.V.Narrow _ _ _ := ⟨f.over.pow _, h⟩
  rw [pow_succ'] at h
  refine ⟨_, add_halves δ ▸ (h.of_mul f.over (f.over.pow j)).covers (fun M m Λ l => ?_) o⟩
  have k := div_le_div_of_nonneg_right (Sys.mul_le_add_inf n m.source l A D) m.pos.le
  grw [add_div, ← Sys.excess_mul_hull_mul n m l, ← Sys.excess_mul_hull_mul n m l, ← mul_assoc, mul_div_cancel_right₀ _ m.pos.ne', inf_le_right (a := N)] at k
  refine le_of_mul_le_mul_left ?_ p
  linarith [mul_le_mul_of_nonneg_right (excess_triangle₄ N A D) (Sys.hull_nonneg (X := sys N D * M) (k := B.V.const) l),
    mul_le_mul_of_nonneg_left ((f.over.top.mul m).hull_le l) (exc_nonneg A D), mul_le_mul_of_nonneg_left near.2.le l,
    show 0 ≤ exc N A * δ * Λ by positivity]

end SteinbergRankThree.Descent.Compare
