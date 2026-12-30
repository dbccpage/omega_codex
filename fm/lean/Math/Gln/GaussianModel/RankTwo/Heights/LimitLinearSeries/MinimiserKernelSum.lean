import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.LatticeBasis
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Minimiser

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {γ : Weight P} {Λ c e x : ℝ} {V J : K.Mod ι} {B : P → K.Mod ι} {n : ℕ}

variable (γ) in
structure Tight (Λ c x : ℝ) (V : K.Mod ι) (B : P → K.Mod ι) (J : K.Mod ι) : Prop where
  le : J ≤ V
  within : V ≲ J
  cost ⦃t⦄ : |t| = c → len V J + (1 + t) * Λ * γ.lenShare B J ≤ γ.lenHull ((1 + t) * Λ) V B + c * x

theorem tight_of_gap (u : V ≲ᵤ B) (p : 0 < Λ) (c0 : 0 < c) (c1 : c ≤ 1 / 2) (h : len (γ.lenMinimiser ((1 - c) * Λ) V B) (γ.lenMinimiser ((1 + c) * Λ) V B) ≤ x) :
    Tight γ Λ c (2 * x) V B (γ.lenMinimiser Λ V B) := by
  have q : 0 < 1 - c := by linarith
  have a := γ.isLenMinimiser ((1 - c) * Λ) V B; have b := γ.isLenMinimiser ((1 + c) * Λ) V B; have m := γ.isLenMinimiser Λ V B
  generalize γ.lenMinimiser ((1 - c) * Λ) V B = I, γ.lenMinimiser ((1 + c) * Λ) V B = I', γ.lenMinimiser Λ V B = J at *
  have l := a.le_of_lt m (by nlinarith) le_rfl; have l' := m.le_of_lt b (by nlinarith) le_rfl
  have := a.le; have := b.within
  have x0 := mul_nonneg c0.le ((len_nonneg ..).trans h)
  refine ⟨m.le, m.within, fun t e => ?_⟩
  obtain rfl | rfl := (abs_eq c0.le).1 e
  · have := (m.le_len I').trans ((len_mono_left l I').trans h)
    rw [γ.lenShare_quot l' B] at this
    linarith [b.eq, m.cost_minimiser_length_le b.le, mul_le_mul_of_nonneg_left this c0.le]
  · have := ((mul_le_mul_of_nonneg_right (show Λ / 2 ≤ _ by nlinarith) (γ.lenShare_nonneg ..)).trans (a.le_len J)).trans ((len_mono_right I l').trans h)
    rw [γ.lenShare_quot l B] at this
    rw [← sub_eq_add_neg]; linarith [a.eq, m.cost_minimiser_length_le a.le, mul_le_mul_of_nonneg_left this c0.le]

namespace Tight

theorem mono (h : Tight γ Λ c x V B J) (l : x ≤ e) : Tight γ Λ c e V B J :=
  ⟨h.1, h.2, fun t a => (h.3 a).trans (by have := a ▸ abs_nonneg t; gcongr)⟩

theorem congr {B' : P → K.Mod ι} (h : Tight γ Λ c x V B J) (k : ∀ z, V ⊓ B z = V ⊓ B' z) : Tight γ Λ c x V B' J :=
  ⟨h.1, h.2, by simpa only [γ.lenHull_congr k, ← γ.lenShare_inf_kernel h.1 B, k, γ.lenShare_inf_kernel h.1 B'] using h.3⟩

variable (h : Tight γ Λ c x V B J) (u : V ≲ᵤ B) (p : 0 < Λ) (c0 : 0 < c) (c1 : c ≤ 1)
include h u p c0 c1

theorem sum_le {G : Fin n → K.Mod ι} (w : ∀ j, V ≲ G j) (a : ∀ j, γ.lenHull Λ V B ≤ len V (G j) + e)
    (b : ∀ j, len (γ.lenMinimiser Λ V B) (G j) ≤ γ.lenHull Λ (γ.lenMinimiser Λ V B) B + e) : LenLe (n * (2 * e) + x) (Finset.univ.sup fun j => V ⊓ G j) J := by
  have m := γ.isLenMinimiser Λ V B
  generalize γ.lenMinimiser Λ V B = I at m b
  have ⟨l, v, cost⟩ := h
  have l' := m.le; have v' := m.within
  refine LenLe.trans (Y := I) ?_ ⟨by within, le_of_mul_le_mul_left ?_ c0⟩
  · refine ((LenLe.finsetSup (e := 2 * e) (Z := fun _ => I) .univ fun j => ⟨by within, ?_⟩).trans_le Finset.sup_const_le).mono (by simp)
    have := w j
    linarith [len_eq_of_le_left l' (G j), len_split (G j) l', a j, b j, γ.lenHull_le_mul Λ I B, m.eq]
  · have q : 0 ≤ 1 + -c := by linarith
    have a := cost (t := -c) (by simp [abs_of_pos c0])
    have b := γ.lenHull_le ((1 + -c) * Λ) B (sup_le l' l)
    rw [γ.lenShare_sup B I J] at b
    linarith [len_eq_of_le_left l' J, mul_le_mul_of_nonneg_left (m.le_len J) q]

theorem le_sum {G : Fin n → K.Mod ι} {S : Fin n → Set Site} {Z} (w : ∀ j, V ≲ G j) (z : V ≲ Z) (e0 : 0 ≤ e) (x0 : 0 ≤ x) (o : ∀ j, Lies (S j)ᶜ J ∧ Lies (S j)ᶜ Z)
    (g : Pairwise fun j k => Lies (S j)ᶜ (G k)) (a : ∀ j, ∀ W ≤ V, Lies (S j)ᶜ W → |len W (G j) - γ.lenHull Λ W B| ≤ e) :
    LenLe (len J Z / (1 + c) ^ n + (x + 4 * e / c)) J ((Finset.univ.sup fun j => V ⊓ G j) ⊔ Z) := by
  have ⟨l, v, cost⟩ := h
  have (s : Finset (Fin n)) : ∃ W ≤ J, W ≤ (Finset.univ.sup fun j => V ⊓ G j) ⊔ Z ∧ (∀ j ∉ s, Lies (S j)ᶜ W) ∧ LenLe (len J Z / (1 + c) ^ s.card + (x + 4 * e / c)) J W := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨J ⊓ Z, inf_le_left, inf_le_of_right_le le_sup_right, fun j _ => Class.inf _ (o j).1 (o j).2, by within, by simp; positivity⟩
    | cons j s m k =>
      obtain ⟨W, i, i', f, y, k⟩ := k
      have := w j
      refine ⟨W ⊔ G j ⊓ J, sup_le i inf_le_right, sup_le i' (le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) (by order))), fun k m => ?_, by within, ?_⟩
      · rw [Finset.mem_cons, not_or] at m; exact Class.sup _ (f k m.2) (Class.inf _ (g m.1) (o k).1)
      have b : Λ * γ.lenShare B J - (len J W + c * x) / (1 + c) ≤ γ.lenHull Λ W B := γ.le_lenHull fun I i₁ w₁ => by
        rw [sub_le_comm, le_div_iff₀ (by positivity)]
        linarith [cost (t := c) (abs_of_pos c0), γ.lenHull_le ((1 + c) * Λ) B ((i₁.trans i).trans l), len_triangle V J I, len_triangle J W I,
          mul_nonneg c0.le (len_nonneg W I)]
      have q : (len J W + c * x) / (1 + c) ≤ len J Z / (1 + c) ^ (s.card + 1) + (x + 4 * e / c) - 2 * e := by
        rw [div_le_iff₀ (by positivity), pow_succ, ← div_div, sub_mul, add_mul, div_mul_cancel₀ _ (by positivity)]
        linarith [div_mul_cancel₀ (4 * e) c0.ne', mul_le_of_le_one_right e0 c1]
      rw [← sup_inf_assoc_of_le _ i, len_inf', Finset.card_cons]
      linarith [len_eq_of_le_left i (G j), (abs_le.1 (a j J l (o j).1)).2, (abs_le.1 (a j W (i.trans l) (f j m))).1, γ.lenHull_le_mul Λ J B]
  obtain ⟨W, -, i, -, k⟩ := this .univ
  simpa using k.trans_le i

end Tight
end RankTwoForms.Heights
