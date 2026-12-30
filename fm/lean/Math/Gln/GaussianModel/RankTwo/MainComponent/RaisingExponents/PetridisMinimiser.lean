import Gln.GaussianModel.RankTwo.MainComponent.Basic.Cancellation
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Minimiser

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {Ω : Type} (v : Weight Ω) {S T : Set Site} {X : K.Mod Unit} {B : Ω → K.Mod Unit} {Λ : ℝ}
  (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (x : Lies S X) (b : ∀ ω, Lies (S ∪ T) (B ω)) (u : X ≲ᵤ B) (l : 0 ≤ Λ)
include cS cT d x b u l

theorem exists_minimiser_off : ∃ Y ≤ X, X ≲ Y ∧ Lies S Y ∧
    ∀ Z ≤ X, X ≲ Z → Lies Tᶜ Z → len X Y + Λ * v.lenShare B Y ≤ len X Z + Λ * v.lenShare B Z := by
  obtain ⟨t, p, k⟩ := u.exists_pos
  have z := twist_le X p.le
  have h : Submodular (Set.Icc (twist t X) X ∩ {Y | Lies Tᶜ Y}) fun Y => len X Y + Λ * v.lenShare B Y := by
    refine ⟨⟨X, ⟨z, le_rfl⟩, Lies.compl x d.symm⟩, ⟨X, _, within_twist t X, Set.inter_subset_left⟩,
      fun a b => ⟨⟨le_sup_of_le_left a.1.1, sup_le a.1.2 b.1.2⟩, (Lies Tᶜ).sup a.2 b.2⟩,
      fun a b => ⟨⟨le_inf a.1.1 b.1.1, inf_le_of_left_le a.1.2⟩, (Lies Tᶜ).inf a.2 b.2⟩, ?_,
      fun c => ContinuousOn.preimage_isClosed_of_isClosed (continuousOn_of_len (1 + Λ * v.mass) ?_) (isClosed_Icc.inter (Lies.closed _)) isClosed_Iic,
      0, fun _ h => add_nonneg (len_nonneg ..) (mul_nonneg l (v.lenShare_nonneg _ _ (u.of_within h.1.2.within)))⟩
    · rintro Y Z ⟨⟨_, i⟩, -⟩ ⟨⟨_, j⟩, -⟩
      linear_combination Λ * v.lenShare_submodular B Y Z + len_modular_right i Z
    · rintro Y - Z ⟨⟨_, j⟩, -⟩ a b
      grw [len_triangle X Z Y, v.lenShare_le_add_len B Y Z]
      linarith [len_nonneg Y Z, mul_nonneg (mul_nonneg l v.mass_nonneg) (len_nonneg Z Y)]
  have lies := h.lies_greatestMin (cS.union cT)
  obtain ⟨⟨⟨lo, hi⟩, y : Lies _ _⟩, m⟩ := h.greatest
  generalize (greatestMin _ _ : K.Mod Unit) = Y at lies lo hi y m
  refine ⟨Y, hi, ⟨t, lo⟩, Lies.mono (Lies.inter y (lies ?_)) (by sites), fun Z i w o => ?_⟩
  · rintro g f Z ⟨⟨i, j⟩, o⟩
    have e : move g X = X := Lies.fixed (Lies.inl x) f
    refine ⟨⟨⟨by simpa [e] using (move g).mono i, e ▸ (move g).mono j⟩, lies_move.2 (Lies.mono o fun a n m => n ?_)⟩, ?_⟩
    · rwa [← g.injective (f _ (.inr m))]
    · rw [← len_move g X Z, ← v.lenShare_move g B Z]; simp only [e, Lies.fixed (b _) f, le_refl]
  · refine (m (Y := Z ⊔ twist t X) ⟨⟨le_sup_right, sup_le i z⟩, show Lies _ _ by sites⟩).trans ?_
    grw [v.lenShare_sup_of_le k, len_mono_right X (le_sup_left (a := Z)) w]

theorem exists_petridis_mean : ∃ Y ≤ X, X ≲ Y ∧ Lies S Y ∧ len X Y ≤ Λ * v.lenShare B X ∧ ∀ E, 0 < rk E → On (S ∪ T)ᶜ E →
    ∀ J ≤ Y ⊓ sub E, Y ⊓ sub E ≲ J → Lies Tᶜ J → Λ * v.lenShare (fun ω => B ω ⊔ J) (Y ⊓ sub E) ≤ len (Y ⊓ sub E) J := by
  obtain ⟨Y, i, w, y, h⟩ := exists_minimiser_off v cS cT d x b u l
  refine ⟨Y, i, w, y, ?_, fun E p e J j w' o => ?_⟩
  · linarith [h X le_rfl .rfl (by sites), len_self X, mul_nonneg l (v.lenShare_nonneg B Y)]
  obtain ⟨Z, c, z, k⟩ := exists_cancels p (cS.union cT) e (j.trans inf_le_right)
  obtain ⟨w'', k⟩ := k Y (Lies.inl y) w'
  have a := c.le (Lies.inl y) (j.trans inf_le_left)
  have s {J Z} (c : Cancels E (S ∪ T) J Z) (j : J ≤ Y) : v.lenShare B J = rk E * v.lenShare B Z :=
    (v.congr fun ω => c.len_eq (b ω) ((j.trans i).trans_within (u.within ω))).trans (v.const_mul ..)
  rw [v.lenShare_quot j B, k, s c (j.trans inf_le_left), s (.inf e (Lies.inl y) p) inf_le_left]
  linear_combination rk E * (h Z (a.trans i) (w.trans w'') (z T Set.subset_union_right o) - len_add a i (w.trans w''))

end RankTwoForms.Component
