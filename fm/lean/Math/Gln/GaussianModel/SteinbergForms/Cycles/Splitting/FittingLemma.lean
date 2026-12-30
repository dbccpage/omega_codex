import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.BoundedRankQuotient

noncomputable section
namespace SteinbergForms.Cycle.Split.Fan
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I J : Type} [DecidableEq I] [Fintype J] [LinearOrder J] {ε : ℝ} (F : Fan Ω J)
  {T W I₀ I₁ C₀ C₁ : Ω.Sub Unit} {A B : Finset I → Ω.Sub Unit} {s t : Finset I}
set_option linter.unusedSectionVars false

def base : Class Ω := On (F.away univ)

variable {F} in
theorem base_away (h : F.base W) (u) : On (F.away u) W := On.mono h (by simp +contextual [Flags.away, Set.subset_def])

variable {F} in
theorem base_off (h : F.base W) (j) : On (F.sites j)ᶜ W := by simpa [Flags.away] using base_away h {j}

theorem rk_two_eq (s : Finset J) : rk (s.inf F.two) = 2 ^ #s * ∏ j ∈ s, F.w j := by
  simpa [F.rk_two, prod_mul_distrib] using quotRank_inf_sup_eq_prod F.apart F.on_two (fun _ => Class.bot _) s

theorem off_two {j} {s : Finset J} (n : j ∉ s) : On (F.sites j)ᶜ (s.inf F.two) := Class.finsetInf _ fun i m => On.compl (F.on_two i) (F.apart (by grind))

theorem on_away_relation_of_notMem {j} {s : Finset J} (n : j ∉ s) : On (F.away s) (F.tie j) := F.on_away fun _ m => F.on_tie (by grind)

theorem excess_kernel_le₂ (a : F.base T) (b : F.base W) (h : ∀ j, exc (T ⊓ F.one j ⊓ (W ⊔ F.tie j)) W ≤ ε * F.w j) (s : Finset J) :
    exc (T ⊓ s.inf F.two ⊓ s.inf (W ⊔ F.tie ·)) W ≤ (exc T W + (2 ^ #s - 1) * ε) * ∏ j ∈ s, F.w j := by
  induction s using cons_induction with
  | empty => simp
  | cons j s n ih =>
    set Z := T ⊓ s.inf F.two ⊓ s.inf (W ⊔ F.tie ·)
    have o : On (F.sites j)ᶜ Z := Class.inf _ (Class.inf _ (base_off a j) (F.off_two n))
      (Class.finsetInf _ fun i m => Class.sup _ (base_off b j) (F.on_tie (by grind)))
    have x := F.on_two j; have y := F.on_one j
    rw [← compl_compl (F.sites j)] at x y
    have p := (excess_inf_sup_eq_mul₅ o (base_off b j) x y).trans_le (mul_le_mul_of_nonneg_right ih (by simp))
    have q := (excess_sup_left₄ _ W).trans_le <| (excess_inf_eq_mul_rank (Class.inf _ (Class.inf _ (base_away a s) (F.on_far n (F.on_one j))) (Class.sup _ (base_away b s) (F.on_away_relation_of_notMem n)))
      (base_away b s) (F.on_inf F.on_two)).trans_le (mul_le_mul_of_nonneg_right (h j) (by simp))
    refine (((nearly p).and (nearly q)).le (le_of_eq (by rw [F.exc_two_one, F.rk_two_eq, prod_cons, card_cons]; ring))).excess_le_of_nearly fun v l ⟨p, q⟩ => q ?_
    simp only [inf_cons, Lin.Sub.mem_inf] at l
    have z : v ∈ Z ⊓ F.two j := ⟨⟨⟨l.1.1, l.1.2.2⟩, l.2.2⟩, l.1.2.1⟩
    obtain ⟨u, i, k⟩ := mem_sup_iff.1 (inf_sup_le' o (base_off b j) x y ⟨z, p z⟩)
    exact Lin.Sub.mem_sup.2 ⟨u, ⟨⟨⟨i.1.1.1.1, i.2⟩, mem_of_eq (sub_mem l.2.1 (inl k.1.2)) (by simp)⟩, i.1.1.1.2⟩, _, k.1.2, by simp⟩

variable (le : ∀ j, F.tie j ≤ F.space j)
include le

theorem space_inf_le (a : F.base T) (b : F.base W) (j) : F.space j ⊓ (T ⊔ W ⊔ F.tie j) ≤ T ⊓ F.space j ⊔ (W ⊔ F.tie j) := by
  rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ (le j),
    Indep.sup_inf (On.indep_compl (F.on_space j) (base_off a j)).symm (On.indep_compl (F.on_space j) (base_off b j)).symm]
  order

theorem fitting (t : F.base T) (i₀ : F.base I₀) (i₁ : F.base I₁) (c₀ : F.base C₀) (c₁ : F.base C₁) (l : I₀ ≤ T) (k : T ≤ I₁ ⊔ C₁) (m : C₀ ≤ C₁) (e : 0 ≤ ε)
    (h : ∀ j, exc (I₀ ⊓ F.space j ⊓ (C₁ ⊔ F.tie j)) (C₀ ⊔ F.tie j) ≤ ε * F.w j)
    (g : ∀ j, exc (I₁ ⊓ F.one j ⊓ (C₁ ⊔ I₀ ⊔ F.tie j)) (C₁ ⊔ I₀) ≤ ε * F.w j) (s : Finset J) :
    exc (T ⊓ s.inf F.two ⊓ s.inf (I₀ ⊔ C₀ ⊔ F.tie ·)) (I₀ ⊔ T ⊓ C₁ ⊓ s.inf F.two ⊓ s.inf (C₀ ⊔ F.tie ·)) ≤
      (exc I₁ (C₁ ⊔ I₀) + (#s + 1) * 2 ^ #s * ε) * ∏ j ∈ s, F.w j := by
  have w := Class.sup _ c₁ i₀
  have p := F.excess_kernel_le₂ (ε := ε) (Class.sup _ i₁ w) w (fun j => .trans (excess_mono₃ (by
    rw [Indep.sup_inf (On.indep_compl (F.on_one j) (base_off i₁ j)).symm (On.indep_compl (F.on_one j) (base_off w j)).symm, sup_comm,
      sup_inf_assoc_of_le _ (inf_le_left.trans le_sup_left)]; order) le_rfl) ((excess_sup_left₄ _ _).trans_le (g j))) s
  have q (j) (i : j ∈ s) : Nearly (2 ^ #s * ε * ∏ j ∈ s, F.w j) fun v => v ∈ T ⊓ C₁ ⊓ s.inf F.two → v ∈ I₀ ⊔ C₀ ⊔ F.tie j → v ∈ C₀ ⊔ F.tie j := by
    have n := notMem_erase j s
    have o := Class.sup _ (base_away c₀ _) (F.on_away_relation_of_notMem n)
    have := excess_inf_eq_mul_rank (Class.sup _ (Class.inf _ (Class.inf _ (base_away i₀ _) (F.on_far n (F.on_space j))) (Class.sup _ (base_away c₁ _) (F.on_away_relation_of_notMem n))) o) o
      (F.on_inf F.on_two)
    refine (nearly (this.trans_le ?_)).mono fun v p a b => p ⟨?_, inf_mono (f := F.two) (erase_subset ..) a.2⟩
    · have := F.prod_pos (s.erase j); have := F.pos j
      grw [excess_sup_left₄, F.rk_two_eq, h, ← mul_prod_erase _ _ i, card_erase_le]
      exacts [le_of_eq (by ring), one_le_two]
    obtain ⟨u, x, y⟩ := mem_sup_iff.1 (F.space_inf_le le i₀ c₀ j ⟨F.two_le j (mem_finsetInf.1 a.2 j i), b⟩)
    exact mem_sup_iff.2 ⟨u, x, y, sub_mem (H := C₁ ⊔ F.tie j) (inl a.1.2) (sup_le_sup_right m (F.tie j) x)⟩
  have := F.prod_pos s
  refine (((nearly p).and ((Nearly.sum s q).lift 1 (T ⊓ C₁ ⊓ s.inf F.two) I₀)).le (by rw [excess_sup_left₄, Finset.sum_const, nsmul_eq_mul]; nlinarith)).excess_le_of_nearly
    fun v a ⟨p, q⟩ => ?_
  have b := p ⟨⟨mem_of (k a.1.1) (by order), a.1.2⟩, mem_of a.2 (inf_mono_fun fun _ _ => by order)⟩
  obtain ⟨u, x, y⟩ := mem_sup_iff.1 ((Indep.sup_inf (On.indep_compl (base_away c₁ s) (F.on_inf F.on_two)) (On.indep_compl (base_away i₀ s) (F.on_inf F.on_two))).le
    ⟨b, a.1.2⟩)
  obtain ⟨c, x, y, q⟩ := q (v - u) ⟨⟨sub_mem (H := T) a.1.1 (l x.1), y.1⟩, y.2⟩ (mem_of_eq (A := I₀) x.1 (by simp))
  exact mem_sup_iff.2 ⟨c, ⟨x, mem_finsetInf.2 fun j i => q j i x (mem_of_eq (sub_mem (mem_finsetInf.1 a.2 j i) (inl (inl y))) (by simp))⟩, y⟩

variable (a : ∀ s, F.base (A s)) (b : ∀ s, F.base (B s))
include a b

theorem space_inf_cut (j) : F.space j ⊓ cut (A · ⊓ F.space j) (B · ⊔ F.tie j) s t = F.space j ⊓ (cut A B s t ⊔ F.tie j) := by
  have := F.space_inf_le le (Class.finsetSup (s := t) _ fun i _ => a (s.erase i)) (b s) j
  rw [cut, cut, ← finsetSup_inf fun _ => (On.indep_compl (F.on_space j) (base_off (a _) j)).symm]
  rw [sup_comm _ (B s)] at this
  exact le_antisymm (inf_le_inf_left _ (by order)) (le_inf inf_le_left (this.trans (by order)))

theorem corner_inf_cut {j u} (m : j ∈ u) : F.corner F.two ∅ ⊓ (cut A B s t ⊔ F.tie j) ≤ cut (A · ⊓ F.corner F.two u) (B · ⊔ u.sup F.tie) s t := fun v h => by
  have k := F.corner_mono F.two_le (empty_subset {j}) h.1
  have l := F.corner_mono F.two_le (singleton_subset_iff.2 m)
  rw [Flags.corner, inf_singleton] at k l
  have n : j ∉ ({j} : Finset J)ᶜ := by simp
  have := (inf_cut (s := s) (t := t) (fun s => Class.inf _ (base_away (a s) _) (F.on_far n (F.on_space j))) (fun s => Class.sup _ (base_away (b s) _) (F.on_away_relation_of_notMem n))
    (F.on_inf F.on_two) (Class.bot _)).ge ⟨k.2, inl ((F.space_inf_cut le a b j).ge ⟨k.1, h.2⟩).2⟩
  exact mem_of this.2 (sup_le_sup (sup_le (sup_le_sup_left (le_sup m) _) bot_le) (sup_mono_fun fun _ _ => (inf_assoc ..).trans_le (inf_le_inf_left _ l)))

variable (ma : ∀ s t, s ⊆ t → A s ≤ A t ⊔ B t) (mb : Monotone B)
  (reg : Regular (fun s : Finset (I ⊕ J) => A s.toLeft ⊓ F.corner F.one s.toRight) (fun s => B s.toLeft ⊔ s.toRight.sup F.tie) (ε * ∏ j, F.w j))

omit le a b in
theorem cut_sum (A B : Finset I → Finset J → Ω.Sub Unit) (s : Finset (I ⊕ J)) :
    cut (fun s => A s.toLeft s.toRight) (fun s => B s.toLeft s.toRight) s (t.map .inl) = cut (A · s.toRight) (B · s.toRight) s.toLeft t := by
  simp only [cut, sup_map]; congr 2; ext1; dsimp; congr 1 <;> ext <;> simp

include ma mb reg

omit le in
theorem regular_face (u : Finset J) : Regular (A · ⊓ u.inf F.space) (B · ⊔ u.sup F.tie) (ε * ∏ j ∈ u, F.w j) ∧
    (0 ≤ ε → Regular (A · ⊓ F.corner F.two u) (B · ⊔ u.sup F.tie) (2 ^ Fintype.card J * ε * ∏ j, F.w j)) := by
  have x (s) := Class.inf _ (base_away (a s) uᶜ) (Class.finsetInf (s := u) _ fun j m => F.on_far (by simpa) (F.on_space j))
  have y (s) := Class.sup _ (base_away (b s) uᶜ) (Class.finsetSup (s := u) _ fun j m => F.on_away_relation_of_notMem (j := j) (by simpa))
  have p (s t) (l : s ⊆ t) : A s ⊓ u.inf F.space ≤ A t ⊓ u.inf F.space ⊔ (B t ⊔ u.sup F.tie) := by
    grw [ma s t l, Indep.sup_inf (On.indep_compl (base_away (a t) u) (F.on_inf F.on_space)) (On.indep_compl (base_away (b t) u) (F.on_inf F.on_space))]; order
  have q : Monotone (B · ⊔ u.sup F.tie) := mb.sup monotone_const
  refine (and_iff_left_of_imp fun h e => ?_).2 fun s t c l n => ?_
  · simp only [Flags.corner, ← inf_assoc]
    have := F.prod_pos u
    simpa using (Regular.mul x y (F.on_inf F.on_two) (Class.bot _) h p q).le (δ := 2 ^ Fintype.card J * ε * ∏ j, F.w j)
      (by grw [excess_bot₂, F.rk_inf_two, ← prod_mul_prod_compl u]; exact le_of_eq (by ring))
  have h := reg (s.disjSum u) (t.map .inl) (.inl c) (by simpa [subset_iff] using l) (by simpa)
  have k := defect_mul x y (F.on_inf F.on_one) (Class.bot _) (cut_mono (t := t) p q (subset_insert c s))
  simp only [cut_sum (A · ⊓ F.corner F.one ·) (B · ⊔ ·.sup F.tie)] at h
  simp only [toLeft_insert_inl, toRight_insert_inl, toLeft_disjSum, toRight_disjSum, Flags.corner, ← inf_assoc] at h
  simp only [sup_bot_eq] at k
  rw [k, excess_bot₂, F.rk_inf_one, ← prod_mul_prod_compl u, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (F.prod_pos _)

theorem quotRank_inf_one_cut_le (l : t ⊆ s) (j) : exc (A s ⊓ F.one j ⊓ (cut A B s t ⊔ F.tie j)) (cut A B s t) ≤ ε * F.w j := by
  have h := reg (s.disjSum ∅) (t.map .inl) (.inr j) (by simpa [subset_iff] using l) (by simp)
  simp only [cut_sum (A · ⊓ F.corner F.one ·) (B · ⊔ ·.sup F.tie)] at h
  simp only [toLeft_insert_inr, toRight_insert_inr, toLeft_disjSum, toRight_disjSum, insert_empty, sup_singleton, sup_empty] at h
  have n : j ∉ ({j} : Finset J)ᶜ := by simp
  have c := base_away (class_cut (s := s) (t := t) _ a b) {j}ᶜ
  have e : F.corner F.one ∅ = F.one j ⊓ ({j} : Finset J)ᶜ.inf F.one := by simp [F.corner_of_notMem (notMem_empty j)]
  refine le_of_mul_le_mul_right ?_ (F.prod_pos {j}ᶜ)
  rw [mul_assoc, ← Fintype.prod_eq_mul_prod_compl, ← F.rk_inf_one,
    ← excess_inf_eq_mul_rank (Class.inf _ (Class.inf _ (base_away (a s) _) (F.on_far n (F.on_one j))) (Class.sup _ c (F.on_away_relation_of_notMem n))) c (F.on_inf F.on_one)]
  refine le_trans ?_ h
  refine excess_le_of_inf (fun v k => Lin.Sub.mem_inf.2 ⟨⟨k.1.1.1, e.ge ⟨k.1.1.2, k.2⟩⟩, ?_⟩) fun v k => ?_
  · simpa only [Flags.corner, inf_singleton, ← inf_assoc, sup_bot_eq] using (Lin.Sub.mem_inf.1 <| (inf_cut (fun s => Class.inf _ (base_away (a s) _) (F.on_far n (F.on_space j)))
      (fun s => Class.sup _ (base_away (b s) _) (F.on_away_relation_of_notMem n)) (F.on_inf F.on_one) (Class.bot _)).ge
        ⟨k.2, inl ((F.space_inf_cut le a b j).ge ⟨F.two_le j (F.one_le j k.1.1.2), k.1.2⟩).2⟩).2
  exact (sup_bot_eq (cut A B s t)).le ((inf_cut (U := F.away univ) (s := s) (t := t) (X := F.corner F.one ∅) a b
    (by simpa [Flags.corner] using F.on_inf (s := univ) F.on_one) (Class.bot _)).le
    ⟨e.ge ⟨k.1.1.1.2, k.1.2⟩, k.2⟩).2

end SteinbergForms.Cycle.Split.Fan
