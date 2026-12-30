import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles

namespace SteinbergRankThree.Lam.Ideals

open GaussianFoundations Maass RankTwoForms Half Function Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {h : Fin 4 → Gt} {ε : ℝ}

theorem inf_le_sec {ψ φ : Profile 𝔾} (a : Fits T ψ) (b : Fits T φ) (p : 0 < ε) :
    T.source.space ⊓ ((frame T h 0).D (frame T h 1) ψ ⊓ (frame T h 2).D (frame T h 3) φ) ≤
      sec T fun g z => near h 0 1 (ψ.lower (3 * ε)) g z * near h 2 3 (φ.lower (3 * ε)) g z := by
  rw [D_frame, D_frame]
  refine (T.inf_le_ideal (sparse_back a.sparse) (sparse_back b.sparse) (fun k => ?_) p).trans (ideal_mono ?_)
  · rw [peak_back, peak_back, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]; exact max_lt (a.wide k) (b.wide k)
  filter_upwards [graphWeight_le a.sparse p h 0 1, graphWeight_le b.sparse p h 2 3] with i a b g z
  exact (mul_le_mul' (a g z) (b g z)).trans (mul_pow ..).ge

end SteinbergRankThree.Lam.Ideals
