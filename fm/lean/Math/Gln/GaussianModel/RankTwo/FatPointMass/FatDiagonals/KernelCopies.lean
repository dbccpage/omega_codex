import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

namespace RankTwoForms.Diagonals
open GaussianFoundations Maass Lin.Sub Equiv

variable {Ω : Lin} [Sited Ω] {R : Set Site} {I N Z : Ω.Sub Unit} {g : Perm Site} {θ : ℝ} {t : ℕ}

theorem excess_sup_perm_le (r : R.Countable) (f : ∀ s ∈ R, g s = s) (i : IndepOver R Z (perm g Z)) (n : On R N) (l : I ≤ N) (lt : exc N Z < t * θ) :
    exc I (Z ⊔ perm g Z) ≤ t * excessOver₂ R I Z + θ := by
  have (t : ℕ) : ∃ W, excessOver₂ R I W ≤ t * excessOver₂ R I Z ∧ (excessOver₂ R W (Z ⊔ perm g Z) ≤ θ ∨ excessOver₂ R W Z + t * θ ≤ exc N Z) := by
    induction t with
    | zero => exact ⟨N, by simp [excessOver₂_of_on_right r n, excessOver₂_of_on_left r n, excess_eq_zero₂.2 l]⟩
    | succ t h =>
      push_cast
      obtain ⟨W, a, b⟩ := h
      by_cases s : excessOver₂ R W (Z ⊔ perm g Z) ≤ θ
      · exact ⟨W, by linarith [excessOver₂_nonneg R I Z], .inl s⟩
      obtain ⟨h, fix, U, u, w⟩ := exists_indepOver r (Z.prod (perm g Z)) W
      obtain ⟨V, v, v'⟩ := i
      obtain ⟨u, u'⟩ : On (R ∪ U) Z ∧ On (R ∪ U) (perm g Z) := ⟨by simpa using Class.map _ (f := .fst) u, by simpa using Class.map _ (f := .snd) u⟩
      rw [← excessOver₂_perm_left r fix W, (IndepOver.symm ⟨U, Class.sup _ u u', w⟩).excOver_eq r] at s b
      rw [← excessOver₂_perm_left r fix W, (IndepOver.symm ⟨U, u, w⟩).excOver_eq r] at b
      rw [← excessOver₂_perm_right r fix] at a
      generalize perm h W = W at *
      have m := excessOver₂_inf_inf r I I W (perm g Z)
      rw [inf_idem, excessOver₂_perm_right r f] at m
      refine ⟨W ⊓ perm g Z, by linarith, .inr ?_⟩
      have le := excess_mono₃ (le_refl W) (sup_le_sup_left (inf_le_right (a := W) (b := perm g Z)) Z)
      rw [(On.indepOver (Class.inf _ (On.inl w) (On.inr v')) (On.inter u v) (by grind)).excOver_eq r]
      have b := b.resolve_left s
      rw [exc.eq_1 W (Z ⊔ W ⊓ _), show W ⊔ (Z ⊔ W ⊓ perm g Z) = W ⊔ Z by order, sup_comm Z (_ ⊓ _)] at le
      rw [exc] at b ⊢
      linarith
  obtain ⟨W, a, b | b⟩ := this t
  · linarith [excess_le_excOver_add r I W (Z ⊔ perm g Z)]
  · linarith [excessOver₂_nonneg R W Z]

end RankTwoForms.Diagonals
