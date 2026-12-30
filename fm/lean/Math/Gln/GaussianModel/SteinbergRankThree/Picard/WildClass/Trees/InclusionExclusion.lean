import Gln.GaussianModel.SteinbergRankThree.Surface.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations Finset

variable {Ω : Lin} [Ranked Ω] {κ : Type} {𝓓 : Set (Ω.Sub Unit)} {A B Z : Ω.Sub Unit} {Y : κ → Ω.Sub Unit}

def corank (Z : Ω.Sub Unit) : ℝ := 1 - rk Z

theorem corank_nonneg (Z : Ω.Sub Unit) : 0 ≤ corank Z := sub_nonneg.2 (by simpa using rk_mono (le_top : Z ≤ ⊤))

structure IsDistrib (𝓓 : Set (Ω.Sub Unit)) : Prop where
  top : ⊤ ∈ 𝓓
  inf ⦃A B : Ω.Sub Unit⦄ : A ∈ 𝓓 → B ∈ 𝓓 → A ⊓ B ∈ 𝓓
  sup ⦃A B : Ω.Sub Unit⦄ : A ∈ 𝓓 → B ∈ 𝓓 → A ⊔ B ∈ 𝓓
  le ⦃A B Z : Ω.Sub Unit⦄ : A ∈ 𝓓 → B ∈ 𝓓 → Z ∈ 𝓓 → A ⊓ (B ⊔ Z) ≤ A ⊓ B ⊔ A ⊓ Z

namespace IsDistrib

variable (h : IsDistrib 𝓓) (z : Z ∈ 𝓓)
include h z

theorem corank_inf (a : A ∈ 𝓓) (b : B ∈ 𝓓) : corank (Z ⊔ A ⊓ B) = corank (Z ⊔ A) + corank (Z ⊔ B) - corank (Z ⊔ A ⊔ B) := by
  have e : (Z ⊔ A) ⊓ (Z ⊔ B) = Z ⊔ A ⊓ B := le_antisymm (by have := h.le (h.sup z a) z b; have := h.le b z a; order) sup_inf_le
  have := rk_sup_add_inf (Z ⊔ A) (Z ⊔ B)
  rw [e, ← sup_sup_distrib_left, ← sup_assoc] at this
  unfold corank; linarith

theorem corank_eq_zero (y : ∀ j, Y j ∈ 𝓓) {s : Finset κ} (k : ∀ a ∈ s, corank (Z ⊔ Y a) = 0) : corank (Z ⊔ s.inf Y) = 0 := by
  induction s using cons_induction with
  | empty => simp [corank]
  | cons a s n i =>
    refine le_antisymm ?_ (corank_nonneg _)
    rw [inf_cons, h.corank_inf z (y a) (inf_mem _ h.top (fun _ a _ => h.inf a) _ _ fun j _ => y j), k a (by simp), i (by grind)]
    simp [corank_nonneg]

theorem corank_eq_sum (y : ∀ j, Y j ∈ 𝓓) {s : Finset κ} (k : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → corank (Z ⊔ Y a ⊔ Y b) = 0) :
    corank (Z ⊔ s.inf Y) = ∑ a ∈ s, corank (Z ⊔ Y a) := by
  induction s using cons_induction with
  | empty => simp [corank]
  | cons a s n i =>
    rw [inf_cons, h.corank_inf z (y a) (inf_mem _ h.top (fun _ a _ => h.inf a) _ _ fun j _ => y j), i (by grind),
      h.corank_eq_zero (h.sup z (y a)) y (by grind), sum_cons, sub_zero]

theorem corank_eq (y : ∀ j, Y j ∈ 𝓓) (k : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → corank (Z ⊔ Y a ⊔ Y b ⊔ Y c) = 0) (q : κ → κ → ℝ)
    (e : ∀ a b, a ≠ b → corank (Z ⊔ Y a ⊔ Y b) = q a b) (s : Finset κ) :
    corank (Z ⊔ s.inf Y) = ∑ a ∈ s, corank (Z ⊔ Y a) - (∑ a ∈ s, ∑ b ∈ s, q a b - ∑ a ∈ s, q a a) / 2 := by
  induction s using cons_induction with
  | empty => simp [corank]
  | cons a s n i =>
    have l : ∑ b ∈ s, corank (Z ⊔ Y a ⊔ Y b) = ∑ b ∈ s, q a b := sum_congr rfl fun b _ => e a b (by grind)
    have r : ∑ b ∈ s, corank (Z ⊔ Y a ⊔ Y b) = ∑ b ∈ s, q b a := sum_congr rfl fun b _ => by rw [sup_right_comm, e b a (by grind)]
    rw [inf_cons, h.corank_inf z (y a) (inf_mem _ h.top (fun _ a _ => h.inf a) _ _ fun j _ => y j), i,
      h.corank_eq_sum (h.sup z (y a)) y fun b _ c _ => k a b c (by grind) (by grind)]
    simp only [sum_cons, sum_add_distrib]; linarith

end IsDistrib

end SteinbergRankThree.Picard.Wild
