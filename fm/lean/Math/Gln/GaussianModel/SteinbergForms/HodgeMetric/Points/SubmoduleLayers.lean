import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length

namespace SteinbergForms.Cover.Points

open GaussianFoundations RankTwoForms ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {ι I : Type} [Finite ι] {S T : K.Mod ι}

theorem len_layer (w : S ≲ T) (U F : K.Mod ι) : len (U ⊓ (S ⊔ F)) (T ⊔ F) + len S (T ⊔ (F ⊔ U)) ≤ len S (T ⊔ F) := by
  rw [← len_sup_of_le (Y := S) (W := F) (Z := T ⊔ F) le_sup_right, len_eq_of_le_right (S ⊔ F) (sup_le_sup_left (le_sup_left (b := U)) T),
    len_sup_of_le (le_sup_of_le_right le_sup_left), add_comm, inf_comm]
  exact add_le_add_right (len_mono_left (inf_le_inf_left _ (le_sup_of_le_right le_sup_right)) _) _

theorem exists_layer [Fintype I] [Nonempty I] (w : S ≲ T) (w' : T ≲ S) {L : ℕ → K.Mod ι} (m : Monotone L) {U : I → K.Mod ι} {κ : I → ℕ}
    (u : ∀ i, U i ≤ L (κ i + 1)) : ∃ (i : I) (s : Finset I), (∀ j ∈ s, j ≠ i ∧ κ j = κ i) ∧ let F := L (κ i) ⊔ s.sup U
      len (U i ⊓ (S ⊔ F)) (T ⊔ F) + len (U i ⊓ (T ⊔ F)) (S ⊔ F) ≤ (len S T + len T S) / Fintype.card I := by
  classical
  by_contra! h
  let f (F) := len S (T ⊔ F) + len T (S ⊔ F)
  have a : Antitone f := fun F G l => add_le_add (len_mono_right _ (sup_le_sup_left l _)) (len_mono_right _ (sup_le_sup_left l _))
  have (s : Finset I) (k) (l : ∀ i ∈ s, κ i ≤ k) (o : s.Nonempty) : #s * ((len S T + len T S) / Fintype.card I) + f (L k ⊔ s.sup U) < f ⊥ := by
    induction s using induction_on_max_value κ generalizing k with
    | empty => simp at o
    | insert i s n b ih =>
      have e : L (κ i) ⊔ (s.filter (κ · = κ i)).sup U = L (κ i) ⊔ s.sup U := le_antisymm (sup_le_sup_left (sup_mono (filter_subset ..)) _) <|
        _root_.sup_le le_sup_left (Finset.sup_le fun j c => (b j c).lt_or_eq.elim (fun l => le_sup_of_le_left ((u j).trans (m l)))
          fun e => le_sup_of_le_right (le_sup (mem_filter.2 ⟨c, e⟩)))
      have A := h i (s.filter (κ · = κ i)) (by grind)
      have B : #s * ((len S T + len T S) / Fintype.card I) + f (L (κ i) ⊔ s.sup U) ≤ f ⊥ :=
        s.eq_empty_or_nonempty.elim (fun e => by simpa [e] using a bot_le) fun o => (ih _ b o).le
      have C := a (show L (κ i) ⊔ s.sup U ⊔ U i ≤ L k ⊔ (insert i s).sup U by grw [sup_insert, sup_assoc, sup_comm (U i), m (l i (by simp))])
      simp only [e, card_insert_of_notMem n, Nat.cast_succ, f] at A B C ⊢
      linarith [len_layer w (U i) (L (κ i) ⊔ s.sup U), len_layer w' (U i) (L (κ i) ⊔ s.sup U)]
  exact (this univ _ (fun _ => le_sup) univ_nonempty).not_ge (by simp [f, mul_div_cancel₀, add_nonneg, len_nonneg])

end SteinbergForms.Cover.Points
