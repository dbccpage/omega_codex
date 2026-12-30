import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.Volume
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Orthogonal

namespace RankTwoForms.Hybrid.RescaledLength
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Finset Surf
open scoped Nat
variable {A : Multi} {n : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s t : Finset (Fin n)} {B : Ball} {ξ η : NS (A.scaled u n)} {v w : ℝ}

variable (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include pos top

theorem vol_sub_ball₃ (h : O.Small B) (ne : s.Nonempty) {a : ∀ j : Fin n, (A.S j).SystemClass₂} (nef : ∀ j, Nef (a j))
    (x : ((A.diag _).ns (∑ j ∈ s, A.pullback u j (a j)) - O.ball u s B).Nef) :
    ((A.diag _).ns (∑ j, A.pullback u j (a j)) - O.ball u s B).vol = (∏ j ∈ s, dot (a j) (a j) / 2 - O.mass u s B) * ∏ j ∈ sᶜ, dot (a j) (a j) / 2 := by
  have k (s) : HasVol s ((A.diag (Fun.tuples n)).ns (∑ j ∈ s, A.pullback u j (a j))) (∏ j ∈ s, dot (a j) (a j) / 2) := by
    simpa only [map_sum, Hom.numericalMap_pullback pos top _ _ (nef _), IsChange.dot_cl] using hasVol_sum pos top (fun j : Fin n => ((A.diag (Fun.tuples n)).change j).nef (nef j)) s
  have y : HasVol s ((A.diag _).ns (∑ j ∈ s, A.pullback u j (a j)) - O.ball u s B) (∏ j ∈ s, dot (a j) (a j) / 2 - O.mass u s B) := by
    refine ⟨⟨x, fun i m => by rw [map_sub, (k s).1.2 i m, h.degree_ball ne pos top, sub_self]⟩, ?_⟩
    have o := h.ball_mul ne pos top (Multi.id _) (hasVol_sum pos top nef s).1.1 fun j m i => (hasVol_sum pos top nef s).1.2 _ (by simpa)
    have p := h.ball_pow ne pos top (Multi.id _)
    simp only [Hom.numericalMap_id] at o p
    have := add_pow_of_mul_eq_zero ((neg_mul ..).trans (neg_eq_zero.2 o)) (2 * #s - 1)
    rw [Nat.sub_add_cancel (by have := ne.card_pos; omega), neg_add_eq_sub, (even_two_mul _).neg_pow] at this
    rw [NS.coe_sub, this, p, (k s).2]; module
  rw [← sum_add_sum_compl s, map_add, add_sub_right_comm]
  exact (union_compl s ▸ y.add (k sᶜ) disjoint_compl_right).vol

end RankTwoForms.Hybrid.RescaledLength
