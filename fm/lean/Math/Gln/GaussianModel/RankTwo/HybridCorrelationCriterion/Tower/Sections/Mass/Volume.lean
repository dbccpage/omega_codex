import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Lemmas
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.ProjectionFormula
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.TopPowers

namespace RankTwoForms.Hybrid.RescaledLength
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Finset Surf
open scoped Nat
variable {A : Multi} {n : ℕ} [NeZero n] {O : Origins A} {u : ℕ → ℕ} {s t : Finset (Fin n)} {B : Ball} {ξ η : NS (A.scaled u n)} {v w : ℝ}

structure HasVol (s : Finset (Fin n)) (ξ : NS (A.scaled u n)) (v : ℝ) : Prop where
  along : NS.Along (s ×ˢ univ) ξ
  pow : ξ.cyc ^ (2 * #s) = ((2 * #s)! * v) • ∏ j ∈ s, A.pt u j

theorem HasVol.add (x : HasVol s ξ v) (y : HasVol t η w) (d : Disjoint s t) : HasVol (s ∪ t) (ξ + η) (v * w) := by
  refine ⟨⟨x.1.1.add y.1.1, fun i m => ?_⟩, ?_⟩
  · rw [union_product, notMem_union] at m; simp [x.1.2 i m.1, y.1.2 i m.2]
  rw [NS.coe_add, card_union_of_disjoint d, mul_add, add_pow, sum_eq_single_of_mem (2 * #s) (by simp)]
  · rw [Nat.add_sub_cancel_left, x.2, y.2, prod_union d, ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add]
    simp only [Algebra.smul_def, Nat.cast_mul, map_mul, map_natCast]; ring
  intro k _ ne
  obtain l | l := ne.lt_or_gt
  · rw [y.1.pow_eq_zero (by simp; omega)]; simp
  · rw [x.1.pow_eq_zero (by simp; omega)]; simp

theorem HasVol.vol (x : HasVol univ ξ v) : ξ.vol = v := by
  have := x.2
  rw [card_fin, mul_comm 2] at this
  simp [NS.vol, this, deg_prod_pt, Nat.factorial_ne_zero]

variable (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include pos top

theorem hasVol_sum {a : ∀ j : Fin n, (A.S j).SystemClass₂} (h : ∀ j, Nef (a j)) (s) : HasVol s (∑ j ∈ s, A.pullback u j (a j)) (∏ j ∈ s, dot (a j) (a j) / 2) := by
  induction s using Finset.induction with
  | empty => exact ⟨⟨by simp, by simp⟩, by simp⟩
  | insert j s m ih =>
    rw [sum_insert m, prod_insert m, insert_eq]
    refine .add ⟨⟨(steady_pullback pos top (h j)).nef, fun i m => ?_⟩, ?_⟩ ih (by simpa)
    · simp only [mem_product, mem_singleton, mem_univ, and_true] at m; simp [degree_pullback pos top j (h j), m]
    · simp [sq, pullback_mul_pullback pos top j (h j) (h j), mul_div_cancel₀]

theorem vol_sub_ball (h : O.Small B) (ne : s.Nonempty) {a : ∀ j : Fin n, (A.S j).SystemClass₂} (nef : ∀ j, Nef (a j))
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
