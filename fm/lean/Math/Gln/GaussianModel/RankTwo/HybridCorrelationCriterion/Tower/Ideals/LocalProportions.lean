import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Basic

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub

namespace Diamond
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {K K' X : SubsystemClass Ω}

theorem triangle (K K' X : SubsystemClass Ω) :
    Diamond (K' * full K.whole * full X.whole) ((K + K') * full X.whole) ((K' + X) * full K.whole) ((K + X) * full K'.whole) := by
  obtain ⟨C₁, N₁, A₁, T₁, t₁, -, c₁, n₁, a₁, rfl⟩ := K.exists_off Set.countable_empty
  obtain ⟨C₂, N₂, A₂, T₂, t₂, _, c₂, n₂, a₂, rfl⟩ := K'.exists_off t₁
  obtain ⟨C₃, N₃, A₃, T₃, -, _, _, _, _, rfl⟩ := X.exists_off (t₁.union t₂)
  simp only [whole_subsystemClassMk, full_sys]
  refine ⟨C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ C₂ ⊓ N₃, N₁ ⊓ C₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, N₁ ⊓ C₂ ⊓ N₃, C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, N₁ ⊓ N₂ ⊓ N₃, A₁ ⊔ A₂ ⊔ A₃, ?_, ?_, ?_, ?_,
    le_inf le_sup_right le_sup_left, sup_le_sup le_sup_left le_sup_right⟩
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₃ᶜ), Indep.sup_inf] <;> sites
  · rw [subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_mul (S := T₁ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_mul c₂ n₂ a₂, subsystemClassMk_mul (S := T₃ᶜ)]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₂ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites

theorem mul (h : K.Over k F) (h' : K'.Over k F) (x : X.Over k F) :
    Diamond (K * K' + X) ((K + X) * full K'.whole) ((K' + X) * full K.whole) ((K + K') * full X.whole) ∧
      Diamond ((K' + X) * K) (K * full K'.whole * full X.whole) (K * K' + X) ((K + X) * full K'.whole) := by
  obtain ⟨C₁, N₁, A₁, T₁, t₁, -, c₁, n₁, a₁, rfl⟩ := K.exists_off Set.countable_empty
  obtain ⟨C₂, N₂, A₂, T₂, t₂, _, c₂, n₂, a₂, rfl⟩ := K'.exists_off t₁
  obtain ⟨C₃, N₃, A₃, T₃, -, _, _, _, _, rfl⟩ := X.exists_off (t₁.union t₂)
  have l₁ := (over_subsystemClassMk.1 h).2.1; have l₂ := (over_subsystemClassMk.1 h').2.1; have l₃ := (over_subsystemClassMk.1 x).2.1
  simp only [whole_subsystemClassMk, full_sys]
  refine ⟨⟨C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, N₁ ⊓ C₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, C₁ ⊓ C₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ C₂ ⊓ N₃, N₁ ⊓ N₂ ⊓ N₃, A₁ ⊔ A₂ ⊔ A₃, ?a, ?_, ?b, ?_,
    le_inf (by gcongr) (by gcongr), sup_le_sup le_sup_left le_sup_left⟩,
    C₁ ⊓ N₂ ⊓ N₃, _, C₁ ⊓ C₂ ⊓ N₃ ⊔ C₁ ⊓ N₂ ⊓ C₃, _, _, _, ?_, ?b, ?_, ?a, le_inf (sup_le (by gcongr) (by gcongr)) (by gcongr), sup_le_sup_left le_sup_right _⟩
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₂ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_mul (S := T₁ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_mul c₁ n₁ a₁, subsystemClassMk_add (S := T₃ᶜ)] <;> sites
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₃ᶜ), Indep.sup_inf] <;> sites
  · rw [subsystemClassMk_mul c₁ n₁ a₁, subsystemClassMk_mul (S := T₃ᶜ)] <;> sites
  · rw [subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_mul (S := T₁ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites

theorem anti (l : K ≤ K') (X : SubsystemClass Ω) : Diamond (K * full X.whole) (K' * full X.whole) (K + X) (K' + X) := by
  obtain ⟨C, D, N, A, T, t, -, ⟨c, d, n, a⟩, m, rfl, rfl⟩ := exists_off_of_le l Set.countable_empty
  obtain ⟨C', N', A', T', -, e, c', n', a', rfl⟩ := X.exists_off t
  simp only [whole_subsystemClassMk, full_sys, subsystemClassMk_mul (S := T), subsystemClassMk_add (S := T), c, d, n, a, On.compl c' e, On.compl n' e, On.compl a' e]
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, le_inf (inf_le_inf_right _ m) le_sup_left, sup_le_sup_left le_sup_right _⟩

theorem part (h : K.Over k F) (x : X.Over k F) : Diamond (K * X) (K * full X.whole) (full K.whole * X) (K + X) := by
  obtain ⟨C, N, A, C', N', A', T, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair K X
  simp only [whole_subsystemClassMk, full_sys, subsystemClassMk_mul (S := T), subsystemClassMk_add (S := T), c, n, a, c', n', a']
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, le_inf (inf_le_inf_left _ (over_subsystemClassMk.1 x).2.1) (inf_le_inf_right _ (over_subsystemClassMk.1 h).2.1), le_rfl⟩

theorem sup (K : SubsystemClass Ω) (C C' N A) : Diamond (K * full (sys N A)) (K + subsystemClassMk C N A) (K + subsystemClassMk C' N A) (K + subsystemClassMk (C ⊔ C') N A) := by
  obtain ⟨S, s, _, _, _⟩ := exists_sites C N A
  obtain ⟨S', s', _, -⟩ := exists_sites C' N A
  obtain ⟨J, V, B, T, -, _, j, v, b, rfl⟩ := K.exists_off (s.union s')
  rw [full_sys, subsystemClassMk_mul j v b, subsystemClassMk_add j v b, subsystemClassMk_add j v b, subsystemClassMk_add j v b]
  refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, le_inf le_sup_left le_sup_left, ?_⟩
  simp only [inf_comm V]; rw [Indep.sup_inf, sup_sup_distrib_left]
  all_goals sites

theorem add_mul_le (K K' X Y : SubsystemClass Ω) : K * K' + X * Y ≤ (K + X) * (K' + Y) := by
  obtain ⟨C₁, N₁, A₁, T₁, t₁, -, c₁, n₁, a₁, rfl⟩ := K.exists_off Set.countable_empty
  obtain ⟨C₂, N₂, A₂, T₂, t₂, _, c₂, n₂, a₂, rfl⟩ := K'.exists_off t₁
  obtain ⟨C₃, N₃, A₃, T₃, t₃, _, c₃, n₃, a₃, rfl⟩ := X.exists_off (t₁.union t₂)
  obtain ⟨C₄, N₄, A₄, T₄, -, _, _, _, _, rfl⟩ := Y.exists_off ((t₁.union t₂).union t₃)
  rw [subsystemClassMk_mul c₁ n₁ a₁, subsystemClassMk_mul c₃ n₃ a₃, subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_add (S := T₁ ∪ T₂), subsystemClassMk_mul (S := T₁ ∪ T₃),
    inf_inf_inf_comm N₁ N₃, sup_sup_sup_comm A₁ A₃]
  · exact subsystemClassMk_le (by rw [inf_inf_inf_comm C₁, inf_inf_inf_comm N₁]; exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right))
  all_goals sites

end Diamond

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {K K' X Y : ∀ n, SubsystemClass (Ω n)} {α : Type*} {s : Finset α} {C C' N A : ∀ n, (Ω n).Sub Unit}

macro "class_combination " t:term : tactic => `(tactic| linear_combination (norm := exact le_of_eq (by module)) $t:term)

omit [∀ n, Complete (Ω n)] [Nonempty ι] in
theorem divisor_add_comm (K X : ∀ n, SubsystemClass (Ω n)) : divisor 𝓕 (K + X) = divisor 𝓕 (X + K) := congrArg _ (funext fun _ => SubsystemClass.add_comm ..)

theorem localShare_congr (e : ∀ᶠ n in 𝓕.𝒰, K n = K' n) (e' : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : localShare 𝓕 K X = localShare 𝓕 K' Y :=
  congrArg₂ (· - ·) (divisor_congr e) (divisor_congr ((e.and e').mono fun _ h => congrArg₂ (· + ·) h.1 h.2))

theorem localShare_nonneg (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) : 0 ≤ localShare 𝓕 K X := sub_nonneg.2 (divisor_add_le h x)

theorem localShare_le_divisor (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) : localShare 𝓕 K X ≤ divisor 𝓕 K := sub_le_self _ (divisor_nonneg (h.1.add x))

theorem divisor_le_add (h : IsIdeal 𝓕 K) (x : IsIdeal 𝓕 X) : divisor 𝓕 K ≤ divisor 𝓕 X + localShare 𝓕 K X := by
  rw [localShare, divisor_add_comm]; class_combination divisor_add_le x h.1

theorem localShare_mono (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) (l : ∀ᶠ n in 𝓕.𝒰, X n ≤ Y n) : localShare 𝓕 K X ≤ localShare 𝓕 K Y :=
  sub_le_sub_left (divisor_anti (h.1.add x) (h.1.add y) (l.mono fun _ => SubsystemClass.add_le_add le_rfl)) _

theorem localShare_anti (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') (l : ∀ᶠ n in 𝓕.𝒰, K n ≤ K' n) (x : IsPart 𝓕 X) : localShare 𝓕 K' X ≤ localShare 𝓕 K X := by
  have d := h.mul (isIdeal_full x.2)
  have := divisor_submodular d.1 (h'.mul (isIdeal_full x.2)) (h.1.add x) (h'.1.add x) (d.2.trans (h.add x).2.symm) (l.mono fun _ l => .anti l _)
  rw [divisor_mul_full h x.2, divisor_mul_full h' x.2] at this
  unfold localShare; class_combination this

theorem localShare_mul_mul (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) :
    localShare 𝓕 (K * K') (X * Y) ≤ localShare 𝓕 K X + localShare 𝓕 K' Y := by
  have := divisor_anti ((h.mul h').1.add (x.mul y)) ((h.add x).mul (h'.add y)).1 (.of_forall fun _ => Diamond.add_mul_le ..)
  rw [divisor_mul (h.add x) (h'.add y)] at this
  simp only [localShare, divisor_mul h h']; class_combination this

theorem localShare_mul_right (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) : localShare 𝓕 K (X * Y) ≤ localShare 𝓕 K X := by
  simpa using (localShare_mul_mul h isIdeal_one x y).trans (add_le_add le_rfl (localShare_le_divisor isIdeal_one y))

theorem localShare_prod_prod {K X : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a ∈ s, IsIdeal 𝓕 (K a)) (x : ∀ a ∈ s, IsPart 𝓕 (X a)) :
    localShare 𝓕 (∏ a ∈ s, K a) (∏ a ∈ s, X a) ≤ ∑ a ∈ s, localShare 𝓕 (K a) (X a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using localShare_le_divisor (𝓕 := 𝓕) isIdeal_one isIdeal_one.1
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h x
    grw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, localShare_mul_mul h.1 (.prod h.2) x.1 (.prod x.2), ih h.2 x.2]

theorem localShare_triangle (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') (x : IsPart 𝓕 X) : localShare 𝓕 K X ≤ localShare 𝓕 K K' + localShare 𝓕 K' X := by
  have p := h'.mul (isIdeal_full h.whole)
  have d := p.mul (isIdeal_full x.2)
  have y := (h'.add x).mul (isIdeal_full h.whole)
  have := divisor_submodular d.1 ((h.add h'.1).mul (isIdeal_full x.2)) y.1 ((h.add x).mul (isIdeal_full h'.whole)).1 (d.2.trans y.2.symm) (.of_forall fun _ => .triangle ..)
  simp only [divisor_mul_full p x.2, divisor_mul_full h' h.whole, divisor_mul_full (h.add x) h'.whole, divisor_mul_full (h'.add x) h.whole,
    divisor_mul_full (h.add h'.1) x.2] at this
  unfold localShare; class_combination this

theorem localShare_mul_le (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') (x : IsPart 𝓕 X) :
    localShare 𝓕 (K * K') X ≤ localShare 𝓕 K X + localShare 𝓕 K' X + divisor 𝓕 (K + K') := by
  have d := (h.mul h').add x
  have y := (h'.add x).mul (isIdeal_full h.whole)
  have := divisor_submodular d.1 ((h.add x).mul (isIdeal_full h'.whole)) y.1 ((h.add h'.1).mul (isIdeal_full x.2)).1 (d.2.trans y.2.symm)
    (by filter_upwards [h.isOver, h'.isOver, x.1] with _ a b c using (Diamond.mul a b c).1)
  simp only [divisor_mul_full (h.add x) h'.whole, divisor_mul_full (h'.add x) h.whole, divisor_mul_full (h.add h'.1) x.2] at this
  simp only [localShare, divisor_mul h h']; class_combination this

theorem divisor_mul_add_le (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') (x : IsPart 𝓕 X) : divisor 𝓕 (K * K' + X) ≤ divisor 𝓕 (K + X) + divisor 𝓕 (K' + X) := by
  have d := (h'.add x).mul h
  have y := (h.mul h').add x
  have p := h.mul (isIdeal_full h'.whole)
  have := divisor_submodular d.1 (p.mul (isIdeal_full x.2)) y.1 ((h.add x).mul (isIdeal_full h'.whole)).1 (d.2.trans y.2.symm)
    (by filter_upwards [h.isOver, h'.isOver, x.1] with _ a b c using (Diamond.mul a b c).2)
  simp only [divisor_mul_full (h.add x) h'.whole, divisor_mul_full p x.2, divisor_mul_full h h'.whole, divisor_mul (h'.add x) h] at this
  class_combination this

theorem localShare_prod_le {K : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a ∈ s, IsIdeal 𝓕 (K a)) (c : Set.Pairwise s fun a b => divisor 𝓕 (K a + K b) = 0) (x : IsPart 𝓕 X) :
    localShare 𝓕 (∏ a ∈ s, K a) X ≤ ∑ a ∈ s, localShare 𝓕 (K a) X := by
  induction s using Finset.cons_induction with
  | empty => simpa using localShare_le_divisor isIdeal_one x
  | cons a s m ih =>
    rw [Finset.forall_mem_cons] at h
    have : IsIdeal 𝓕 (∏ b ∈ s, K b) ∧ divisor 𝓕 (∏ b ∈ s, K b + K a) ≤ 0 :=
      Finset.prod_induction _ (fun Y => IsIdeal 𝓕 Y ∧ divisor 𝓕 (Y + K a) ≤ 0) (fun _ _ x y => ⟨x.1.mul y.1, (divisor_mul_add_le x.1 y.1 h.1.1).trans (add_nonpos x.2 y.2)⟩)
        ⟨isIdeal_one, by simpa using divisor_add_le isIdeal_one h.1.1⟩ fun b l => ⟨h.2 b l, (c (by simp [l]) (by simp) (ne_of_mem_of_not_mem l m)).le⟩
    grw [Finset.prod_cons, Finset.sum_cons, localShare_mul_le h.1 this.1 x, divisor_add_comm, this.2, ih h.2 (c.mono (by simp)), add_zero]

theorem localShare_sup_le (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 fun n => subsystemClassMk (C n) (N n) (A n)) (y : IsPart 𝓕 fun n => subsystemClassMk (C' n) (N n) (A n)) :
    localShare 𝓕 K (fun n => subsystemClassMk (C n ⊔ C' n) (N n) (A n)) ≤
      localShare 𝓕 K (fun n => subsystemClassMk (C n) (N n) (A n)) + localShare 𝓕 K fun n => subsystemClassMk (C' n) (N n) (A n) := by
  have r : 𝓕.Rational fun n => sys (N n) (A n) := by simpa using x.2
  have d := h.mul (isIdeal_full r)
  have := divisor_submodular d.1 (h.add x) (h.1.add y) (h.1.add ⟨(x.1.and y.1).mono fun _ h => h.1.sup h.2, by simpa⟩) (d.2.trans (h.add y).2.symm) (.of_forall fun _ => .sup ..)
  rw [divisor_mul_full h r] at this
  unfold localShare; class_combination this

theorem localShare_le_smul (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) : localShare 𝓕 K X ≤ limShare 𝓕 X • divisor 𝓕 K := by
  have f := isIdeal_full h.whole
  have := divisor_submodular (h.1.mul x) (h.mul (isIdeal_full x.2)) (f.1.mul x) (h.1.add x) (by rw [limShare_mul h.1 x, limShare_mul f.1 x, h.2, f.2])
    ((h.isOver.and x.1).mono fun _ h => .part h.1 h.2)
  rw [divisor_mul_full h x.2, divisor_mul_part h x, divisor_mul_part f x] at this
  simp only [localShare, h.divisor_eq, whole_full, sub_full] at this ⊢; class_combination this

theorem localShare_finsetSup_le {C : α → ∀ n, (Ω n).Sub Unit} (h : IsIdeal 𝓕 K) (r : 𝓕.Rational fun n => sys (N n) (A n))
    (c : ∀ a ∈ s, ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C a n) ∧ C a n ≤ N n) :
    localShare 𝓕 K (fun n => subsystemClassMk (s.sup (C · n)) (N n) (A n)) ≤ ∑ a ∈ s, localShare 𝓕 K fun n => subsystemClassMk (C a n) (N n) (A n) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine (localShare_le_smul h (isPart_subsystemClassMk r (by simp [Class.bot]))).trans ?_
    rw [limShare_eq (σ := 0) (by simp [exc])]; simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at c
    simp only [Finset.sup_cons, Finset.sum_cons]
    grw [localShare_sup_le h (isPart_subsystemClassMk r c.1) (isPart_subsystemClassMk r ?_), ih c.2]
    exact (s.eventually_all.2 c.2).mono fun n h => ⟨Class.finsetSup _ fun a m => (h a m).1, Finset.sup_le fun a m => (h a m).2⟩

theorem cls_quot_le (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) (e : X = fun n => subsystemClassMk (C n) (N n) (A n)) :
    (1 - limShare 𝓕 X) • NS.cls 𝓕 (fun n => sys (N n) (A n ⊔ C n)) + limShare 𝓕 X • divisor 𝓕 K ≤ divisor 𝓕 X + localShare 𝓕 K X := by
  have (n : I) : ∃ J V B T, On T (C n) ∧ On T (N n) ∧ On T (A n) ∧ On Tᶜ J ∧ On Tᶜ V ∧ On Tᶜ B ∧ K n = subsystemClassMk J V B := by
    obtain ⟨T, t, c, m, a⟩ := exists_sites (C n) (N n) (A n)
    obtain ⟨J, V, B, T', -, d, j, v, b, e⟩ := (K n).exists_off t
    exact ⟨J, V, B, T, c, m, a, On.compl j d, On.compl v d, On.compl b d, e.symm⟩
  choose J V B T c m a j v b k using this
  have sum (n) : (K + X) n = subsystemClassMk (C n ⊓ V n ⊔ N n ⊓ J n) (N n ⊓ V n) (A n ⊔ B n) := by
    rw [Pi.add_apply, SubsystemClass.add_comm, e, k, subsystemClassMk_add (c n) (m n) (a n) (j n) (v n) (b n)]
  have i := h.add x
  have r := i.sub
  have w : 𝓕.Rational fun n => sys (N n) (A n) := by simpa [e] using x.2
  have sub : 𝓕.IsSubsystem N A C (limShare 𝓕 X) := by subst e; exact x.isSubsystem
  have eq := i.divisor_eq
  rw [show (fun n => ((K + X) n).whole) = fun n => (K n).whole * (X n).whole by simp, NS.cls_fun_mul h.whole x.2] at eq
  simp only [sum, sub_subsystemClassMk] at r eq
  have con : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n ⊓ V n) ∧ C n ⊓ V n ≤ C n ⊓ V n ⊔ N n ⊓ J n :=
    (sub.const.and h.isOver).mono fun n h => ⟨(𝓕.const n).inf h.1 (over_subsystemClassMk.1 (k n ▸ h.2)).2.2.1, le_sup_left⟩
  have share : Tendsto (fun n => exc (C n ⊓ V n) (A n ⊔ B n) / exc (C n ⊓ V n ⊔ N n ⊓ J n) (A n ⊔ B n)) 𝓕.𝒰 (𝓝 (limShare 𝓕 X)) := by
    have := x.tendsto.div (i.2 ▸ i.tendsto) one_ne_zero
    rw [div_one] at this
    refine this.congr' ((h.isOver.and w.over).mono fun n ⟨o, o'⟩ => ?_)
    have := (over_subsystemClassMk.1 (k n ▸ o)).2.2.2.2; have := (Sys.over_sys.1 o').2.2
    simp only [Pi.div_apply, sum]
    simp only [e, share_subsys, excess_inf_sup_of_on_compl₂ (c n) (a n) (v n) (b n), excess_inf_sup_of_on_compl₂ (m n) (a n) (v n) (b n)]
    field_simp
  have p := NS.mk_mono (Varieties.cls_pieces r con share)
  have left : limShare 𝓕 X • NS.cls 𝓕 (fun n => sys (C n ⊓ V n) (A n ⊔ B n)) = limShare 𝓕 X • ((NS.cls 𝓕 fun n => (X n).sub) + NS.cls 𝓕 fun n => (K n).whole) := by
    obtain z | z := x.share_mem.1.eq_or_lt
    · simp [← z]
    rw [← NS.cls_fun_mul (x.rational z) h.whole]
    simp only [e, k, sub_subsystemClassMk, whole_subsystemClassMk, sys_mul (c _) (a _) (v _) (b _)]
  have right : (1 - limShare 𝓕 X) • (NS.cls 𝓕 (fun n => sys (N n) (A n ⊔ C n)) + NS.cls 𝓕 fun n => (K n).sub) ≤
      (1 - limShare 𝓕 X) • NS.cls 𝓕 fun n => sys (C n ⊓ V n ⊔ N n ⊓ J n) (A n ⊔ B n ⊔ C n ⊓ V n) := by
    obtain z | z := x.share_mem.2.eq_or_lt
    · simp [z]
    have q := (w.pieces (sub.const.and sub.le) sub.share).2.1 z
    have q' := (r.pieces con share).2.1 z
    have mul : (fun n => sys (N n) (A n ⊔ C n)) * (fun n => (K n).sub) = fun n => sys (N n ⊓ J n) (A n ⊔ C n ⊔ B n) :=
      funext fun n => by simpa [k] using sys_mul (m n) (Class.sup _ (a n) (c n)) (j n) (b n)
    rw [← NS.cls_mul q h.sub]
    refine smul_le_smul_of_nonneg_left (NS.mk_mono (Varieties.Incl.cls_le ?_ (q.mul h.sub).over q')) (sub_pos.2 z).le
    rw [mul]
    refine Varieties.incl_sys (.of_forall fun _ => le_sup_right) q'.over (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
    · filter_upwards [sub.le, h.isOver] with n l o
      have := kernel_quot (C' := ⊥) (c n) (m n) (a n) (Class.bot _) (v n) (b n) l bot_le
      simp only [inf_bot_eq, sup_bot_eq] at this
      rw [← inf_of_le_left (inf_le_inf_left (N n) (over_subsystemClassMk.1 (k n ▸ o)).2.1), inf_assoc (N n ⊓ J n), inf_assoc (N n ⊓ J n), this]; simp
    · filter_upwards [q'.over] with n o
      rw [eq_div_iff (Sys.over_sys.1 o).2.2.ne', one_mul, exc, exc]
      congr 2; order
  simp only [map_add, map_smul] at p
  rw [localShare, eq, h.divisor_eq, divisor]
  simp only [NS.cls] at left right ⊢
  class_combination p + left.ge + right

end RankTwoForms.Hybrid
