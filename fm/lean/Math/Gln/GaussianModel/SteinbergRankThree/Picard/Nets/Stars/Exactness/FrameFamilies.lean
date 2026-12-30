import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Stars

open GaussianFoundations Maass RankTwoForms Half Lam Function Finset

variable {K : Lin} [Tensor K] {V Λ : Type}

theorem inf_finsetSup_of_on {S} {E : K.Sub Unit} (o : On S E) {D : Λ → K.Sub Unit} (h : ∀ b, D b ≤ E ∨ On Sᶜ (D b)) (s : Finset Λ) :
    E ⊓ s.sup D = s.sup (E ⊓ D ·) := by
  obtain ⟨X, Y, l, -, a, b⟩ : ∃ X Y, X ≤ E ∧ On Sᶜ Y ∧ s.sup D = Y ⊔ X ∧ s.sup (E ⊓ D ·) = E ⊓ Y ⊔ X := by
    induction s using cons_induction with
    | empty => exact ⟨⊥, ⊥, by simp⟩
    | cons c s _ ih =>
      obtain ⟨X, Y, l, p, a, b⟩ := ih
      rw [sup_cons, sup_cons, a, b]
      obtain k | k := h c
      · exact ⟨_, Y, sup_le k l, p, sup_left_comm .., by rw [inf_of_le_right k, sup_left_comm]⟩
      · exact ⟨X, _, l, (On _).sup k p, (sup_assoc ..).symm, by rw [(On.indep o k disjoint_compl_right).inf_sup (On.indep o p disjoint_compl_right), sup_assoc]⟩
  rw [a, b, inf_sup_assoc_of_le _ l]

theorem spaces_inf_sup [Complete K] {G : HaarGroup} {P : Type} [MulAction G P] {T : V → Frame K G P} (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites)
    (p q : Λ → V) (α : Λ → Profile G) (A : Finset V) (s : Finset Λ) :
    letI E := A.inf fun v => (T v).space; letI D b := (T (p b)).D (T (q b)) (α b); E ⊓ s.sup D = s.sup (E ⊓ D ·) := by
  induction A using cons_induction with
  | empty => simp
  | cons v A n ih =>
    simp only [inf_cons, inf_assoc, ih]
    refine inf_finsetSup_of_on (T v).on_space (fun b => ?_) s
    by_cases! e : p b = v ∨ q b = v
    · exact .inl (inf_le_of_right_le (by obtain rfl | rfl := e <;> simp))
    exact .inr ((On _).inf (inf_induction (p := (On _ ·)) (by simp) (fun _ a _ => (On _).inf a) fun u m => On.mono (T u).on_space (d (by grind)).subset_compl_right)
      (On.mono (Frame.on_D ..) (Set.union_subset (d e.1).subset_compl_right (d e.2).subset_compl_right)))

variable [Datum] {σ : Scale} [ValuedField K] [AdicField σ K] [Fintype V] [DecidableEq V]

theorem exists_at (T : ℕ → V → Framing K) {S : V → Set Site} (c : ∀ v, (S v).Countable) (d : Pairwise (Disjoint on S))
    (e : ∀ a v, (T a v).label = (T 0 v).label) (l : ∀ a v, (T a v).source.sites ⊆ S v) : ∃ (R : Roots K V) (A : ℕ → R.At), ∀ a v, (A a).framings v = T a v := by
  have this (a v) : ∃ s : (T 0 v).label.Source (canonical (T a v).w), ⟨_, _, (T a v).pos, s⟩ = T a v := by rw [← e a v]; exact ⟨_, rfl⟩
  choose s e using this
  exact ⟨⟨fun v => (T 0 v).label, S, c, d, DisjointFramings.apart ⟨T 0, fun u v n => (d n).mono (l 0 u) (l 0 v)⟩⟩,
    fun a => ⟨_, fun v => (T a v).pos, s a, fun v => (congrArg (·.source.sites) (e a v)).trans_subset (l a v)⟩, e⟩

theorem op_eq {R R' : Roots K V} {A B : R.At} {A' B' : R'.At} (a : ∀ v, A.framings v = A'.framings v) (b : ∀ v, B.framings v = B'.framings v) {f}
    (m : A'.Maps B' f) : A.Maps B f ∧ A.op B f = A'.op B' f := by
  obtain ⟨L⟩ := R; obtain ⟨L'⟩ := R'
  obtain rfl : L = L' := funext fun v => congrArg Framing.label (a v)
  obtain ⟨v, _, s⟩ := A; obtain ⟨v', _, s'⟩ := A'; obtain ⟨w, _, t⟩ := B; obtain ⟨w', _, t'⟩ := B'
  obtain rfl : v = v' := funext fun v => congrArg Framing.w (a v)
  obtain rfl : w = w' := funext fun v => congrArg Framing.w (b v)
  obtain rfl : s = s' := funext fun v => eq_of_heq (Framing.mk.inj (a v)).2.2
  obtain rfl : t = t' := funext fun v => eq_of_heq (Framing.mk.inj (b v)).2.2
  exact ⟨⟨m.1, m.2⟩, rfl⟩

end SteinbergRankThree.Picard.Stars
