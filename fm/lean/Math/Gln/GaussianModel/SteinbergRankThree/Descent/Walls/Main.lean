import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.SharpWalls
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.Main

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid

variable {K F : RankTwoForms.Ground} (e : K.Hom F) (towers : HasTowers K) (hard : Strong K.k) (copies : ∀ n, Nonempty (OrderedCopies e.emb n))
include towers hard copies

theorem eq_of_safe (α : F.S.SystemClass₂) (nef : Nef α) (h : Safe e α) : α = (1, 0) := by
  obtain ⟨a, D⟩ := α
  obtain rfl : a = 1 := funext (Fin.forall_fin_two.2 ⟨by simpa [dot] using h.dot_cl (![0, 1], 0), by simpa [dot] using h.dot_cl (![1, 0], 0)⟩)
  rw [(h.lowering nef).eq_zero ((h.lowering nef).isTrue nef) towers hard copies]

theorem exists_wall {D : F.S.Prim} (plus : Nef (1 / 2, D)) (minus : Nef (1 / 2, -D)) {ε : ℝ} (p : 0 < ε) :
    ∃ k > (0 : ℝ), ∃ X, Wall e (k * (2 + ε)) X ∧ ‖F.S.cls X - k • (1, D)‖ ≤ k * ε := Walls.exists_wall_of_safe (eq_of_safe e towers hard copies) plus minus p

end SteinbergRankThree.Descent
