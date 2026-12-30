import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic

namespace FormsAsCovers.Summit.Tempered

open Infinity Newton
open Capelli hiding Q word

variable {n N : ℕ} {κ : Type} {σ : ℝ} {μ : Bool → Fin n → ℂ} {u : κ → Weights n}

theorem IsCoef.sandwich (h : IsCoef σ μ N u) [NeZero n] (o : 0 ≤ σ) {s t : κ → GL (Fin n) ℂ} {C : ℝ}
    (le : ∀ i a b, (‖(s i).1 a b‖ ≤ C ∧ ‖(s i)⁻¹.1 a b‖ ≤ C) ∧ ‖(t i).1 a b‖ ≤ C ∧ ‖(t i)⁻¹.1 a b‖ ≤ C) :
    IsCoef σ μ N fun i => Capelli.translate (s i) (t i) (u i) := by
  have small e {x y : ℂ} (a : ‖x‖ ≤ C) (b : ‖y‖ ≤ C) : ‖tw e x * tw e y‖ ≤ C * C := by cases e <;> exact norm_mul_le_of_le (by simpa) (by simpa)
  let Moved N (w : κ → Weights n) := ∃ v, IsCoef σ μ N v ∧ ∀ i, w i = Capelli.translate (s i) (t i) (v i)
  have right (L : List _) N' (l : N' + L.length ≤ N) : Moved N' fun i => rights L (Capelli.translate (s i) (t i) (u i)) := by
    induction L generalizing N' with
    | nil => exact ⟨u, h.mono l, fun _ => rfl⟩
    | cons q L ih =>
      obtain ⟨v, c, e⟩ := ih (N' + 1) (by simp at l; omega)
      exact ⟨_, .sum .univ fun a _ => .sum .univ fun b _ => (c.right q.1 a b).smul fun i => small q.1 (le i q.2.1 a).2.1 (le i b q.2.2).2.2, fun i => by
        simpa [e] using LinearMap.congr_fun (rightF_translate (s i) (t i) q.1 q.2.1 q.2.2) (v i)⟩
  have left {D w} (m : D ∈ envelope n) (h : Moved 0 w) : Moved 0 fun i => D (w i) := by
    induction m using Algebra.adjoin_induction generalizing w with
    | algebraMap z => obtain ⟨v, c, e⟩ := h; exact ⟨_, c.const_smul z, by simp [e]⟩
    | add _ _ _ _ a b => obtain ⟨⟨_, c, e⟩, _, d, f⟩ := And.intro (a h) (b h); exact ⟨_, c.add d, by simp [← e, ← f]⟩
    | mul _ _ _ _ a b => exact a (b h)
    | mem _ m =>
      obtain ⟨⟨q, x, y, rfl⟩, v, c, e⟩ := And.intro m h
      exact ⟨_, .sum .univ fun a _ => .sum .univ fun b _ => (c.left (leftDer_mem q a b)).smul fun i => small q (le i a x).1.1 (le i y b).1.2, fun i => by
        simpa [e, between] using LinearMap.congr_fun (leftDer_translate (s i) (t i) q x y) (v i)⟩
  refine (isCoef_iff o).2 ⟨fun i => hasCharacter_of_commute (h.character i) (capAt_translate _ _), fun L l D m M => ?_⟩
  obtain ⟨v, c, e⟩ := left m (right L 0 (by simpa))
  obtain ⟨B, det⟩ : ∃ B, ∀ g : GL (Fin n) ℂ, (∀ a b, ‖g.1 a b‖ ≤ C) → ‖g.1.det‖ ≤ B := ⟨_, fun _ => Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)⟩
  obtain ⟨⟨A, pA, a⟩, K, grow⟩ := And.intro (c.below o (B * M * B)) (exists_harish_le n o)
  refine ⟨A * (1 + n * |C|) ^ K, by positivity, fun i g mem => ?_⟩
  have pC := (norm_nonneg _).trans (le i 0 0).1.1
  simp only [e, translate_apply]
  refine (a i (Matrix.of.symm ((s i).1 * .of g * (t i).1)) ⟨mt (det_sandwich (s i) (t i)).1 mem.1, ?_, ?_⟩).trans ?_
  · simpa using norm_mul_le_of_le (norm_mul_le_of_le (det _ (le i · · |>.1.1)) mem.2.1) (det _ (le i · · |>.2.1))
  · simpa [mul_comm] using norm_mul_le_of_le (norm_mul_le_of_le (det _ (le i · · |>.1.2)) ((norm_inv _).trans_le mem.2.2)) (det _ (le i · · |>.2.2))
  · grw [grow C pC _ _ (le i) g mem.1 _ (Matrix.of.apply_symm_apply _), abs_of_nonneg pC, mul_assoc]

end FormsAsCovers.Summit.Tempered
