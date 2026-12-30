import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Defs

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]

theorem Stage.isTame (s : v.Stage) : s.variety.IsTame := fun X o δ d => by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 o
  obtain ⟨D, -, near, f⟩ := s.exists_finite a (lt_min p (show 0 < exc N A * δ / 4 by positivity))
  rw [lt_min_iff, dist_eq_excess_add_excess] at near
  replace f := f N n (by linarith [excess_triangle₄ N D A, exc_nonneg A D])
  obtain ⟨C, h⟩ := Power.exists_narrow_pow f (half_pos d)
  refine ⟨_, add_halves δ ▸ (pow_one (sys N D) ▸ h 1).covers (fun M m Λ l => ?_) o⟩
  have k := div_le_div_of_nonneg_right (Sys.mul_le_add_inf n m.source l A D) m.pos.le
  grw [add_div, ← Sys.excess_mul_hull_mul n m l, ← Sys.excess_mul_hull_mul n m l, ← mul_assoc, mul_div_cancel_right₀ _ m.pos.ne', inf_le_right (a := N)] at k
  refine le_of_mul_le_mul_left ?_ p
  linarith [mul_le_mul_of_nonneg_right (excess_triangle₄ N A D) (Sys.hull_nonneg (X := sys N D * M) (k := s.variety.const) l),
    mul_le_mul_of_nonneg_left ((f.over.top.mul m).hull_le l) (exc_nonneg A D), mul_le_mul_of_nonneg_left near.2.le l,
    show 0 ≤ exc N A * δ * Λ by positivity]

end SteinbergRankThree.Surface.Var
