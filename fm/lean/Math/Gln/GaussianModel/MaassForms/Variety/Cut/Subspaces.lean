import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.Variety.Cut.Defs

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {α β : Type} {k : SubField Ω} {V : Sys Ω} {J J' : α → Ω.Sub Unit} {C N A C' N' A' M B Z : Ω.Sub Unit} {η η' : ℝ}

namespace Cut

@[simp] theorem pow_unit (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp

theorem excess_inf_sup_of_indep (h : Indep (N.prod A) (M.prod B)) : exc (N ⊓ M) (A ⊔ B) = exc N A * exc M B := by
  obtain ⟨S, p, q⟩ := h
  have f {S} {N A : Ω.Sub Unit} (p : On S (N.prod A)) : On S N ∧ On S A :=
    ⟨by simpa using (On S).map (f := .fst) p, by simpa using (On S).map (f := .snd) p⟩
  exact Maass.excess_inf_sup_of_on_compl₂ (f p).1 (f p).2 (f q).1 (f q).2

theorem sys_mul (h : Indep (N.prod A) (M.prod B)) : sys N A * sys M B = sys (N ⊓ M) (A ⊔ B) := by
  obtain ⟨S, p, q⟩ := h
  have f {S} {N A : Ω.Sub Unit} (p : On S (N.prod A)) : On S N ∧ On S A :=
    ⟨by simpa using (On S).map (f := .fst) p, by simpa using (On S).map (f := .snd) p⟩
  exact Maass.sys_mul (f p).1 (f p).2 (f q).1 (f q).2

theorem excess_sup_of_indep₃ (n : Indep N B) (a : Indep A B) : exc N (A ⊔ B) = exc N A * (1 - rk B) := by
  simpa [excess_of_ge₂] using excess_inf_sup_of_indep (N := N) (A := A) (M := ⊤) (B := B) (by sites)

theorem excess_inf_of_indep (n : Indep N M) (a : Indep A M) : exc (N ⊓ M) A = exc N A * rk M := by
  simpa using excess_inf_sup_of_indep (N := N) (A := A) (M := M) (B := ⊥) (by sites)

theorem excess_inf_left_of_le (l : A ≤ B) : exc (N ⊓ B) A = exc N A - exc N B := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]; ring

theorem excess_sup_of_le₄ (l : C ≤ N) : exc N (A ⊔ C) = exc N A - exc C A := by
  rw [exc, exc, exc, show N ⊔ (A ⊔ C) = N ⊔ A by order, sup_comm C]; ring

theorem exists_off {γ : Type} [Finite α] [Finite β] [Finite γ] (X : α → Ω.Sub Unit) (Y : β → Ω.Sub Unit) (Z : γ → Ω.Sub Unit)
    (h : ∀ a c, Indep (X a) (Z c)) : ∃ g : Perm Site, (∀ a, perm g (X a) = X a) ∧ ∀ b c, Indep (perm g (Y b)) (Z c) := by
  obtain ⟨S, x, z⟩ := Indep.exists_common h
  obtain ⟨T, s, c, z⟩ := On.exists_countable_family z
  obtain ⟨g, f, y⟩ := exists_perm_off_family c (fun a => On.mono (x a) (Set.subset_compl_comm.1 s)) Y
  exact ⟨g, f, fun b c => (On.indep_compl (z c) (y b)).symm⟩

theorem exists_sites [Finite α] {κ : Type} [Finite κ] {X : α → Ω.Sub κ} (h : ∀ l m, l ≠ m → Indep (X l) (X m)) :
    ∃ T : α → Set Site, (∀ l, On (T l) (X l)) ∧ Pairwise fun l m => Disjoint (T l) (T m) := by
  choose S p q using fun l => Indep.exists_common (X := fun _ : Unit => X l) (Y := fun m : {m // l ≠ m} => X m) fun _ m => h _ _ m.2
  refine ⟨fun l => S l ∩ ⋂ m : {m // m ≠ l}, (S m)ᶜ, fun l => On.inter (p l ()) (On.iInter fun m => q m ⟨l, m.2⟩), fun l m n => ?_⟩
  exact Set.disjoint_left.2 fun s a b => Set.mem_iInter.1 b.2 ⟨l, n⟩ a.1

theorem exists_glue [Finite α] {κ : Type} [Finite κ] {X Y : α → Ω.Sub κ} (x : ∀ l m, l ≠ m → Indep (X l) (X m))
    (y : ∀ l m, l ≠ m → Indep (Y l) (Y m)) (h : ∀ l, ∃ g, perm g (X l) = Y l) : ∃ g, ∀ l, perm g (X l) = Y l := by
  choose g e using h
  obtain ⟨S, s, d⟩ := exists_sites x
  obtain ⟨T, t, d'⟩ := exists_sites y
  choose U u c o using fun l => On.exists_countable (On.inter (s l) (on_perm.1 (e l ▸ t l)))
  have v (l) : g l '' U l ⊆ T l := Set.image_subset_iff.2 ((u l).trans Set.inter_subset_right)
  have w (l) : U l ⊆ S l := (u l).trans Set.inter_subset_left
  obtain ⟨f, p⟩ := Site.exists_glue c g (fun l m n => (d n).mono (w l) (w m)) fun l m n => (d' n).mono (v l) (v m)
  exact ⟨f, fun l => (On.congr (o l) (p l)).trans (e l)⟩

theorem exists_rep [Finite α] (X : Sys Ω) (Z : α → Ω.Sub Unit) : ∃ N A, sys N A = X ∧ (∀ a, Indep N (Z a)) ∧ ∀ a, Indep A (Z a) := by
  obtain ⟨S, c, z⟩ := exists_on_family Z
  obtain ⟨N, A, T, -, d, n, a, e⟩ := X.exists_off c
  exact ⟨N, A, e, fun l => On.indep n (z l) d.symm, fun l => On.indep a (z l) d.symm⟩

theorem inf_fill (c : IsCompl N Z) : N ⊓ (N ⊓ A ⊔ Z) = N ⊓ A := by
  have := RankLattice.isModular (α := Ω.Sub Unit)
  rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, c.symm.inf_eq_bot, sup_bot_eq]

theorem excess_top_inf_sup_of_isCompl (c : IsCompl N Z) : exc ⊤ (N ⊓ A ⊔ Z) = exc N A := by
  rw [excess_eq_rank_sub_rank_inf₂ N, ← inf_fill (A := A) c, ← excess_eq_rank_sub_rank_inf₂, inf_fill c, exc, exc, sup_left_comm N, c.sup_eq_top]; simp

variable [Complete Ω]

theorem exists_fill (r : k.Rich) (v : k V.source) : ∃ N A Z, k N ∧ k Z ∧ IsCompl N Z ∧ sys N A = V ∧ sys ⊤ (N ⊓ A ⊔ Z) = V.fill k :=
  have h := Classical.epsilon_spec (r.exists_isCompl (r.swaps_iff_le_exchangeable.1 r.swaps v))
  ⟨_, _, _, v, h.1, h.2, V.sys_source, rfl⟩

theorem rank_fill (r : k.Rich) (v : k V.source) : (V.fill k).rank = V.rank := by
  obtain ⟨N, A, Z, -, -, c, rfl, e⟩ := exists_fill r v
  simp [← e, excess_top_inf_sup_of_isCompl c]

end Cut

theorem exists_knife [Complete Ω] (α : Type) [Countable α] [Countable β] (r : k.Rich) (v : k V.source) (Z : β → Ω.Sub Unit) :
    ∃ J : α → Ω.Sub Unit, Knife k V J ∧ ∀ b l, Indep (Z b) (J l) := by
  obtain ⟨B, e⟩ : ∃ B, sys ⊤ B = V.fill k := ⟨_, rfl⟩
  obtain ⟨S, s, z⟩ := exists_on_family Z
  obtain ⟨T, t, b⟩ := exists_on B
  obtain ⟨g, c, d⟩ := exists_copies α Set.countable_empty t s (by simp)
  refine ⟨fun l => perm (g l) B, ⟨fun l => ?_, fun l => ?_, fun l m n => ?_⟩, fun a l => On.indep (z a) (On.image b _) (d l)⟩
  · rw [← e, ← sys_perm (g l) ⊤ B, Lax.map_top]
  · simp [← Cut.rank_fill r v, ← e, excess_of_ge₂]
  · exact On.indep (On.image b _) (On.image b _) (c.pairwise n)

namespace Knife

theorem comp (h : Knife k V J) {e : β → α} (i : e.Injective) : Knife k V fun l => J (e l) :=
  ⟨fun _ => h.copy _, fun _ => h.rk_eq _, fun _ _ n => h.indep _ _ (i.ne n)⟩

theorem rk_inf (h : Knife k V J) (s : Finset α) : rk (s.inf J) = (1 - V.rank) ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s n e =>
    have i : Indep (s.inf J) (J l) := (Apart _).finsetInf fun m p => h.indep m l (ne_of_mem_of_not_mem p n)
    rw [inf_cons, i.symm.rk_inf, e, h.rk_eq, card_cons, pow_succ']

theorem exists_perm [Finite α] (h : Knife k V J) (h' : Knife k V J') (n : ∀ l, Indep N (J l)) (a : ∀ l, Indep A (J l))
    (n' : ∀ l, Indep N' (J' l)) (a' : ∀ l, Indep A' (J' l)) (e : sys N A = sys N' A') :
    ∃ g, perm g N = N' ∧ perm g A = A' ∧ ∀ l, perm g (J l) = J' l := by
  let F (J : α → Ω.Sub Unit) (N A : Ω.Sub Unit) (o : Option α) := o.elim (N.prod A) fun l => (J l).prod ⊤
  have i {J N A} (h : Knife k V J) (n : ∀ l, Indep N (J l)) (a : ∀ l, Indep A (J l)) : ∀ l m, l ≠ m → Indep (F J N A l) (F J N A m) := by
    rintro (_ | l) (_ | m) e <;> simp only [F, Option.elim]
    exacts [absurd rfl e, by sites [n m, a m], by sites [n l, a l], by sites [h.indep l m (by simpa using e)]]
  obtain ⟨g, p⟩ := Cut.exists_glue (i h n a) (i h' n' a') <| by
    rintro (_ | l)
    · exact (sys_eq_iff.1 e).imp fun g p => by simp [F, p]
    · exact (sys_eq_iff.1 ((h.copy l).trans (h'.copy l).symm)).imp fun g p => by simp [F, p.2]
  exact ⟨g, by simpa [F] using congr(($(p none)).map .fst), by simpa [F] using congr(($(p none)).map .snd),
    fun l => by simpa [F] using congr(($(p l)).map .fst)⟩

end Knife

namespace IsCut
variable [Fintype α] [Fintype β]

theorem nonneg (h : IsCut k J η C N A) : 0 ≤ η := h.rel.elim fun _ p => (sum_nonneg (by simp)).trans p.2.2.2

theorem mono (h : IsCut k J η C N A) (l : η ≤ η') : IsCut k J η' C N A :=
  { h with rel := h.rel.imp fun _ p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.trans l⟩ }

theorem sub (h : IsCut k J η C N A) (c : k C') (l : C' ≤ C) : IsCut k J η C' N A :=
  ⟨c, l.trans h.le, h.source, h.kernel, h.rel.imp fun _ p => ⟨p.1, fun m => l.trans (p.2.1 m), p.2.2⟩⟩

theorem of_le (h : IsCut k J η C N A) (l : C ≤ N') (n : ∀ l, Indep N' (J l)) : IsCut k J η C N' A := { h with le := l, source := n }

protected theorem perm (h : IsCut k J η C N A) (g) : IsCut k (fun l => perm g (J l)) η (perm g C) (perm g N) (perm g A) := by
  obtain ⟨K, c, le, i, s⟩ := h.rel
  exact ⟨k.perm_mem g h.const, by simpa using h.le, fun l => (h.source l).perm g, fun l => (h.kernel l).perm g,
    fun l => perm g (K l), by simpa, by simpa, fun l m n => (i l m n).perm g, by simpa only [← Hom.map_sup, Emb.excess_hom_eq]⟩

theorem comp (h : IsCut k J η C N A) {e : β → α} (inj : e.Injective) : IsCut k (fun l => J (e l)) η C N A := by
  obtain ⟨K, c, le, i, s⟩ := h.rel
  refine ⟨h.const, h.le, fun _ => h.source _, fun _ => h.kernel _, fun l => K (e l), fun _ => c _, fun _ => le _, fun _ _ n => i _ _ (inj.ne n), ?_⟩
  exact ((sum_map univ ⟨e, inj⟩ fun l => exc (K l) (A ⊔ J l)).ge.trans (sum_le_univ_sum_of_nonneg (by simp))).trans s

theorem exists_rel {γ : Type} [Finite γ] (h : IsCut k J η C N A) (n : k N) (Z : γ → Ω.Sub Unit) (c : ∀ z, Indep C (Z z)) (s : ∀ z, Indep N (Z z))
    (a : ∀ z, Indep A (Z z)) (b : ∀ l z, Indep (J l) (Z z)) : ∃ K : α → Ω.Sub Unit, (∀ l, k (K l)) ∧ (∀ l, C ≤ K l) ∧ (∀ l, K l ≤ N) ∧
      (∀ l m, l ≠ m → Indep (K l) (J m)) ∧ (∀ l z, Indep (K l) (Z z)) ∧ ∑ l, exc (K l) (A ⊔ J l) ≤ η := by
  obtain ⟨K, m, le, i, e⟩ := h.rel
  obtain ⟨g, f, o⟩ := Cut.exists_off (Sum.elim ![C, A] J) K Z (by simp [Fin.forall_fin_succ, *])
  have fc : perm g C = C := f (.inl 0)
  have fa : perm g A = A := f (.inl 1)
  have fj (l) : perm g (J l) = J l := f (.inr l)
  refine ⟨fun l => perm g (K l) ⊓ N, fun l => k.inf (k.perm_mem g (m l)) n, fun l => le_inf (by rw [← fc]; simpa using le l) h.le, by simp,
    fun l m n => (fj m ▸ (i l m n).perm g).inf_left (h.source m), fun l z => (o l z).inf_left (s z), (sum_le_sum fun l _ => ?_).trans e⟩
  rw [← (perm g).excess_hom_eq (K l), Hom.map_sup, fa, fj]
  exact excess_mono₃ inf_le_left le_rfl

theorem exists_rel' (h : IsCut k J η C N A) (n : k N) : ∃ K : α → Ω.Sub Unit, (∀ l, k (K l)) ∧ (∀ l, C ≤ K l) ∧ (∀ l, K l ≤ N) ∧
    (∀ l m, l ≠ m → Indep (K l) (J m)) ∧ ∑ l, exc (K l) (A ⊔ J l) ≤ η := by
  simpa using h.exists_rel n Empty.elim (by simp) (by simp) (by simp) (by simp)

theorem sup (h : IsCut k J η C N A) (h' : IsCut k J η' C' N A) : IsCut k J (η + η') (C ⊔ C') N A := by
  obtain ⟨K, c, le, i, s⟩ := h.rel
  obtain ⟨K', c', le', i', s'⟩ := h'.rel
  refine ⟨Class.sup _ h.const h'.const, sup_le h.le h'.le, h.source, h.kernel, K ⊔ K', fun l => Class.sup _ (c l) (c' l),
    fun l => sup_le_sup (le l) (le' l), fun l m n => (i l m n).sup_left (i' l m n), ?_⟩
  exact ((sum_le_sum fun l _ => excess_sup_le₂ ..).trans sum_add_distrib.le).trans (add_le_add s s')

theorem mul (h : IsCut k J η C N A) (n : k N) (m : k M) (i : Indep (C.prod (N.prod A)) (M.prod B)) (s : ∀ l, Indep M (J l)) (b : ∀ l, Indep B (J l)) :
    IsCut k J (η * exc M B) (C ⊓ M) (N ⊓ M) (A ⊔ B) := by
  have f {κ μ ν : Type} [Finite κ] [Finite μ] [Finite ν] {X : Ω.Sub κ} {Y : Ω.Sub μ} {Z : Ω.Sub ν} (p : Indep (X.prod Y) Z) : Indep X Z ∧ Indep Y Z :=
    ⟨.of_apart (by simpa using (Apart Z).map (f := .fst) p), .of_apart (by simpa using (Apart Z).map (f := .snd) p)⟩
  have f' {X : Ω.Sub Unit} (p : Indep X (M.prod B)) : ∀ z, Indep X (![M, B] z) := by simp [Fin.forall_fin_succ, (f p.symm).1.symm, (f p.symm).2.symm]
  have a := f' (f (f i).2).2
  obtain ⟨K, c, le, -, j, o, e⟩ := h.exists_rel n ![M, B] (f' (f i).1) (f' (f (f i).2).1) a fun l => f' (by clear f f' a; sites [s l, b l])
  clear f f'
  refine ⟨k.inf h.const m, inf_le_inf_right _ h.le, fun l => (h.source l).inf_left (s l), fun l => (h.kernel l).sup_left (b l),
    (K · ⊓ M), fun l => k.inf (c l) m, fun l => inf_le_inf_right _ (le l), fun l m n => (j l m n).inf_left (s m), ?_⟩
  grw [← e, sum_mul]
  · refine sum_le_sum fun l _ => ?_
    have : Indep (K l) M ∧ Indep (K l) B ∧ Indep A M ∧ Indep A B := ⟨o l 0, o l 1, a 0, a 1⟩
    rw [sup_right_comm, Cut.excess_inf_sup_of_indep (by sites [s l, b l])]
  · simp

theorem quot (h : IsCut k J η C N A) (n : k N) (l : N ⊓ A ≤ B) (b : ∀ l, Indep B (J l)) : IsCut k J η C N B := by
  obtain ⟨K, c, le, ge, i, s⟩ := h.exists_rel' n
  refine ⟨h.const, h.le, h.source, b, K, c, le, i, (sum_le_sum fun m _ => ?_).trans s⟩
  have e := inf_sup_pow (h.source m) (h.kernel m)
  have := ge m
  rw [Cut.pow_unit] at e
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  gcongr _ - rk ?_
  order

theorem append {J' : β → Ω.Sub Unit} (h : IsCut k J η C N A) (h' : IsCut k J' η' C' N' A') (n : k N) (n' : k N') {S : Set Site}
    (o : On S C ∧ On S N ∧ On S A ∧ ∀ l, On S (J l)) (o' : On Sᶜ C' ∧ On Sᶜ N' ∧ On Sᶜ A' ∧ ∀ l, On Sᶜ (J' l)) :
    IsCut k (Sum.elim J J') (η * exc N' A' + exc N A * η') (C ⊓ C') (N ⊓ N') (A ⊔ A') := by
  obtain ⟨oc, os, oa, oj⟩ := o
  obtain ⟨oc', os', oa', oj'⟩ := o'
  have f {X : Ω.Sub Unit} (x : On S X) (z) : Indep X (Sum.elim ![N', A'] J' z) := On.indep_compl x (by revert z; simp [Fin.forall_fin_succ, *])
  have f' {X : Ω.Sub Unit} (x : On Sᶜ X) (z) : Indep X (Sum.elim ![N, A] J z) := .symm (On.indep_compl (by revert z; simp [Fin.forall_fin_succ, *]) x)
  obtain ⟨K, c, le, -, i, z, e⟩ := h.exists_rel n _ (f oc) (f os) (f oa) fun l => f (oj l)
  obtain ⟨K', c', le', -, i', z', e'⟩ := h'.exists_rel n' _ (f' oc') (f' os') (f' oa') fun l => f' (oj' l)
  clear f f'
  refine ⟨k.inf h.const h'.const, inf_le_inf h.le h'.le, ?_, ?_, Sum.elim (K · ⊓ N') (N ⊓ K' ·), ?_, ?_, ?_, ?_⟩
  · rintro (l | l)
    exacts [(h.source l).inf_left (On.indep_compl (oj l) os').symm, (On.indep_compl os (oj' l)).inf_left (h'.source l)]
  · rintro (l | l)
    exacts [(h.kernel l).sup_left (On.indep_compl (oj l) oa').symm, (On.indep_compl oa (oj' l)).sup_left (h'.kernel l)]
  · rintro (l | l)
    exacts [k.inf (c l) n', k.inf n (c' l)]
  · rintro (l | l)
    exacts [inf_le_inf (le l) h'.le, inf_le_inf h.le (le' l)]
  · rintro (l | l) (m | m) p
    exacts [(i l m (by simpa using p)).inf_left (On.indep_compl (oj m) os').symm, (z l (.inr m)).inf_left (h'.source m),
      (h.source m).inf_left (z' l (.inr m)), (On.indep_compl os (oj' m)).inf_left (i' l m (by simpa using p))]
  · have := exc_nonneg N A
    have := exc_nonneg N' A'
    grw [← e, ← e', Fintype.sum_sum_type, sum_mul, mul_sum]
    gcongr with l _ l _ <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have : Indep (K l) N' ∧ Indep (K l) A' := ⟨z l (.inl 0), z l (.inl 1)⟩
      rw [sup_right_comm, Cut.excess_inf_sup_of_indep (by sites [oj l])]
    · have : Indep (K' l) N ∧ Indep (K' l) A := ⟨z' l (.inl 0), z' l (.inl 1)⟩
      rw [sup_assoc, Cut.excess_inf_sup_of_indep (by sites [oj' l])]

theorem excess_le_of_isCut (h : IsCut k J η C N A) : exc C (A ⊔ univ.inf J) ≤ η := by
  obtain ⟨K, -, le, -, e⟩ := h.rel
  refine le_trans ?_ e
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp [exc]
  | cons l s _ p =>
    have e := inf_sup_pow (h.kernel l).symm ((Apart A).finsetInf (s := s) fun m _ => (h.kernel m).symm)
    simp only [Cut.pow_unit, sup_comm _ A] at e
    grw [inf_cons, sum_cons, e, excess_inf_le₂, p, le l]

theorem share_le (h : IsCut k J η C N A) (b : Knife k V J) : exc C A ≤ (1 - V.rank) ^ Fintype.card α * exc N A + η := by
  have p := Cut.excess_sup_of_indep₃ (N := N) (A := A) (B := univ.inf J) (Indep.symm ((Apart N).finsetInf fun m _ => (h.source m).symm))
    (Indep.symm ((Apart A).finsetInf fun m _ => (h.kernel m).symm))
  have q : exc (C ⊓ (A ⊔ univ.inf J)) A ≤ exc (N ⊓ (A ⊔ univ.inf J)) A := by grw [h.le]
  rw [Cut.excess_inf_left_of_le le_sup_left, Cut.excess_inf_left_of_le le_sup_left, p, b.rk_inf, card_univ] at q
  linarith [h.excess_le_of_isCut]

theorem sys (h : IsCut k J (η * exc N A) C N A) (b : Knife k V J) {j : ℕ} (l : j ≤ Fintype.card α) : Sys.IsCut k V j η (sys C A) (sys N A) :=
  let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin j) (β := α) (by simpa)
  ⟨_, C, N, A, b.comp e.injective, h.comp e.injective, rfl, rfl⟩

end IsCut

theorem Sys.IsCut.exists_off [Fintype α] [Finite β] {X : Sys Ω} (h : Sys.IsCut k V (Fintype.card α) η X (sys N A)) (b : Knife k V J)
    (n : ∀ l, Indep N (J l)) (a : ∀ l, Indep A (J l)) (Z : β → Ω.Sub Unit) (zn : ∀ z, Indep N (Z z)) (za : ∀ z, Indep A (Z z))
    (zj : ∀ l z, Indep (J l) (Z z)) : ∃ C, Maass.IsCut k J (η * exc N A) C N A ∧ sys C A = X ∧ ∀ z, Indep C (Z z) := by
  obtain ⟨J', C, N', A', b', h, rfl, e⟩ := h
  have i := (Fintype.equivFin α).injective
  obtain ⟨g, rfl, rfl, p⟩ := (b'.comp i).exists_perm b (fun _ => h.source _) (fun _ => h.kernel _) n a e
  obtain ⟨u, f, o⟩ := Cut.exists_off (Sum.elim ![perm g N', perm g A'] J) (fun _ : Unit => perm g C) Z (by simp [Fin.forall_fin_succ, zn, za, zj])
  have fn : perm u (perm g N') = perm g N' := f (.inl 0)
  have fa : perm u (perm g A') = perm g A' := f (.inl 1)
  have fj (l) : perm u (J l) = J l := f (.inr l)
  exact ⟨perm u (perm g C), by simpa [p, fn, fa, fj] using ((h.comp i).perm g).perm u, by rw [← fa, sys_perm, sys_perm], o ()⟩

theorem Sys.IsCut.exists_on {j : ℕ} {J : Fin j → Ω.Sub Unit} {X : Sys Ω} (h : Sys.IsCut k V j η X (sys N A)) (b : Knife k V J)
    (n : ∀ l, Indep N (J l)) (a : ∀ l, Indep A (J l)) : ∃ C, Maass.IsCut k J (η * exc N A) C N A ∧ sys C A = X := by
  simpa using Sys.IsCut.exists_off (by simpa using h) b n a Empty.elim (by simp) (by simp) (by simp)

end
end Maass
