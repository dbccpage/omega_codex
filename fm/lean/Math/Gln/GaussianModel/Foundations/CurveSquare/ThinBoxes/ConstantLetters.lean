import Gln.GaussianModel.Foundations.CurveSquare.ThinBoxes.LetterSubstitution
import Gln.GaussianModel.Foundations.Graphs.Heights.PruningInduction

noncomputable section
namespace GaussianFoundations.Rules.Thin
open Finset Lin.Sub Sheaf Places Graphs Heights
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι β : Type} [Finite ι] {U : ℕ → Set Site} {B Y : ℕ → L.Sub Unit} {N : L.Sub ι}
  {V : L.Sheaf ι} {v : L.Place} {θ r a : ℝ}

theorem rise_le_cork_mul (b : Bdl N) (l : sheaf N ≤ V) (p : 0 ≤ a) (F : L.Sheaf ι) : rise F V v a ≤ sheafCorank (sheaf N) * a :=
  (rise_mono le_top l).trans_eq (by rw [rise, top_sup_eq, lenTo_top v p, lenTo_sheaf b v p, sheafCorank_sheaf b]; ring)

theorem within_words (hU : Pairwise fun i j => Disjoint (U i) (U j)) (o : ∀ i, On (U i) (B i)) (o' : ∀ i, On (U i) (Y i)) (b : ∀ i, Bdl (B i))
    (b' : ∀ i, Bdl (Y i)) (oN : ∀ i, On (U i)ᶜ N) (bN : Bdl N) (hθ : 0 < θ) (r0 : 0 ≤ r) (hr : ∀ i, cost v θ (B i) (Y i) ≤ r)
    (s : Finset ℕ) (n : ℝ) (J : Finset β) (S : β → Finset ℕ) (G : β → L.Sheaf ι) (hG : ∀ j ∈ J, S j ⊆ s ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j))
    (lV : sheaf N ≤ V) (hV : ∀ j ∈ J, ∀ T ⊆ S j, #T ≤ n → letters ι Y (S j \ T) ⊓ G j ≤ V) :
    Within v θ (Real.exp (3 * r * #s - n) * sheafCorank (sheaf N)) (J.sup fun j => letters ι B (S j) ⊓ G j) V := by
  have z := sheafCorank_nonneg (sheaf N)
  induction s using Finset.induction generalizing n J S G V with
  | empty =>
    intro a p
    obtain c | c := le_total 0 n
    · rw [rise_of_le (Finset.sup_le fun j hj => by simpa [subset_empty.1 (hG j hj).1, letters, c] using hV j hj ∅)]; positivity
    · exact (rise_le_cork_mul bN lV p _).trans (mul_le_mul (le_mul_of_one_le_left z (by simpa))
        (le_mul_of_one_le_right p (Real.one_le_exp (by positivity))) p (by positivity))
  | insert i s hi ih =>
    let J₁ := {j ∈ J | i ∈ S j}
    let X₁ := J₁.sup fun j => letters ι B ((S j).erase i) ⊓ G j
    let V₁ := sheaf N ⊔ J₁.sup fun j => {T ∈ ((S j).erase i).powerset | #T ≤ n - 1}.sup fun T => letters ι Y ((S j).erase i \ T) ⊓ G j
    let G₂ j := letters ι Y (S j ∩ {i}) ⊓ G j
    let X₂ := J.sup fun j => letters ι B ((S j).erase i) ⊓ G₂ j
    have sub j (hj : j ∈ J) : (S j).erase i ⊆ s := subset_insert_iff.1 (hG j hj).1
    have m₁ {j} (hj : j ∈ J₁) : j ∈ J ∧ i ∈ S j := mem_filter.1 hj
    have a₁ : Within v θ _ X₁ V₁ := ih (n - 1) J₁ _ G
      (fun j hj => ⟨sub j (m₁ hj).1, fun a ha => (hG j (m₁ hj).1).2 a (mem_of_mem_erase ha)⟩) le_sup_left
      fun j hj T hT c => le_sup_of_le_right (le_sup_of_le hj (le_sup_of_le (b := T) (by simp [hT, c]) le_rfl))
    have a₂ : Within v θ _ X₂ V := ih n J _ G₂
      (fun j hj => ⟨sub j hj, fun a ha => (Lies _).inf (lies_letters hU o' (by simp [ne_of_mem_erase ha])) ((hG j hj).2 a (mem_of_mem_erase ha))⟩) lV
      fun j hj T hT c => (hV j hj T (hT.trans (erase_subset ..)) c).trans' (by
        simp only [G₂, letters, ← inf_assoc _ _ (G j), ← inf_union]
        exact inf_le_inf_right _ (inf_mono (by clear * -; grind)))
    have oG j (hj : j ∈ J₁) := (hG j (m₁ hj).1).2 i (m₁ hj).2
    have oX j (hj : j ∈ J₁) : Lies (U i)ᶜ (letters ι B ((S j).erase i) ⊓ G j) := (Lies _).inf (lies_letters hU o (by simp)) (oG j hj)
    have oX₁ : Lies (U i)ᶜ X₁ := (Lies _).finsetSup oX
    have oV₁ : Lies (U i)ᶜ V₁ := (Lies _).sup (lies_sheaf (oN i)) <| (Lies _).finsetSup fun j hj => (Lies _).finsetSup fun T _ =>
      (Lies _).inf (lies_letters hU o' (by simp)) (oG j hj)
    have A {B : L.Sub Unit} {F : L.Sheaf ι} (o : On (U i) B) (h : Lies (U i)ᶜ F) := Lies.apart_compl (lies_sheaf o) h
    have l₁ : (J.sup fun j => letters ι B (S j) ⊓ G j) ≤ sheaf (B i) • X₁ ⊔ X₂ := Finset.sup_le fun j hj => by
      have e : letters ι B (S j) ⊓ G j ≤ letters ι B ((S j).erase i) ⊓ G j := inf_le_inf_right _ (inf_mono (erase_subset ..))
      by_cases c : i ∈ S j
      · rw [sheaf_smul (A (o i) oX₁)]
        exact le_sup_of_le_left (_root_.le_inf (le_sup_of_le (mem_filter.2 ⟨hj, c⟩) e) (inf_le_of_left_le (inf_le c)))
      · exact le_sup_of_le_right (le_sup_of_le hj (e.trans_eq (by simp [G₂, letters, c])))
    have l₂ : sheaf (Y i) • X₁ ≤ X₂ := (smul_finsetSup fun j hj => A (o' i) (oX j hj)).trans_le <| Finset.sup_le fun j hj =>
      le_sup_of_le (m₁ hj).1 (by
        rw [sheaf_smul (A (o' i) (oX j hj)), inf_assoc, inf_comm (G j)]
        simp only [G₂, letters, inter_singleton_of_mem (m₁ hj).2, inf_singleton, le_rfl])
    have l₃ : V₁ ≤ V := _root_.sup_le lV <| Finset.sup_le fun j hj => Finset.sup_le fun T hT => by
      simp only [mem_filter, mem_powerset, subset_erase] at hT
      rw [erase_sdiff_comm, ← sdiff_insert]
      exact hV j (m₁ hj).1 _ (insert_subset (m₁ hj).2 hT.1.1) (by rw [card_insert_of_notMem hT.1.2]; push_cast; linarith [hT.2])
    intro a p
    have b₁ := rise_mono (v := v) (a := a) l₁ (le_refl V)
    have b₂ := (rise_mono le_rfl (sup_le_sup l₂ l₃)).trans (a₁.letter hθ (by positivity) (o i) (o' i) (b i) (b' i) oX₁ oV₁ a p)
    rw [rise_sup] at b₁
    rw [← sub_add, Real.exp_add] at b₂
    rw [card_insert_of_notMem hi, Nat.cast_succ, mul_add_one, add_sub_right_comm, Real.exp_add]
    grw [b₁, b₂, a₂ a p, hr i, Real.exp_one_lt_three.le, ← Real.add_one_le_exp (3 * r)]
    exact le_of_eq (by ring)

end GaussianFoundations.Rules.Thin
