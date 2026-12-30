import Gln.GaussianModel.Foundations.Lines.LatticeModel.Subquotients.Basic

noncomputable section
namespace GaussianFoundations.Lines.Model.Layers
open Function
variable {Λ L L' : Type} [CompleteLattice L] [Legs Λ L] [CompleteLattice L'] [Legs Λ L'] {R S T : Set Λ} {X Y : L} {σ : Type}
  (P : Layers Λ L) {Z : P.Sub}

abbrev legData : LegData Λ P.Sub where
  Free i Z := ∃ X, Free i X ∧ P.cut X = Z
  excess S X Y := excess S (invFunOn P.induce {X | P.Within S X} X) (invFunOn P.induce {X | P.Within S X} Y)

set_option hygiene false in
local macro "as_cut" X:ident h:ident : tactic => `(tactic| (replace $h := P.exists_cut $h; obtain ⟨$X:ident, $h:ident, rfl⟩ := $h))
set_option hygiene false in
local macro "as_induce" X:ident h:ident : tactic => `(tactic| (replace $h := P.exists_induce $h; obtain ⟨$X:ident, $h:ident, rfl⟩ := $h))

section
attribute [local instance] legData

theorem lies_cut (h : Lies S X) : Lies S (P.cut X) := fun i n => ⟨X, h i n, rfl⟩
theorem lies_induce (h : Lies S X) (l : X ≤ P.upper S) : Lies S (P.induce X) := P.cut_eq_induce h l ▸ P.lies_cut h

theorem exists_cut (h : Lies S Z) : ∃ X, Lies S X ∧ P.cut X = Z := by
  have := Legs.finite (L := L)
  obtain ⟨S, rfl⟩ := compl_surjective S
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨Z.1, by simp [Lies], (P.cut_eq_induce (lies_univ _) Z.2.2).trans (P.induce_val Z)⟩
  | @insert i S _ _ ih =>
    obtain ⟨X, a, e⟩ := h i (by simp)
    obtain ⟨Y, b, rfl⟩ := ih fun j m => h j (by simp_all)
    rw [Set.insert_eq, Set.compl_union]; exact P.exists_cut_inter (Free.lies a) b e

theorem exists_induce (h : Lies S Z) : ∃ X, P.Within S X ∧ P.induce X = Z := by
  as_cut X h; exact ⟨_, P.within_cut h, (P.cut_eq h).symm⟩

private theorem excess_within (h : P.Within S X) (k : P.Within S Y) : excess S (P.induce X) (P.induce Y) = excess S X Y :=
  have i : Set.InjOn P.induce {X | P.Within S X} := fun _ a _ b e => ((Within.le_iff a b).1 e.le).antisymm ((Within.le_iff b a).1 e.ge)
  congrArg₂ (excess S) (i.leftInvOn_invFunOn h) (i.leftInvOn_invFunOn k)

private theorem excess_inf_upper (h : Lies S X) (l : X ≤ P.upper S) (k : Lies S Y) : excess S X (P.upper S ⊓ Y) = excess S X Y := by
  rw [← excess_self_inf S, ← inf_assoc, inf_eq_left.2 l, excess_self_inf S]

theorem excess_cut (h : Lies S X) (l : X ≤ P.upper S) (k : Lies S Y) : excess S (P.induce X) (P.cut Y) = excess S X (Y ⊔ P.null S) := by
  have w := P.within_cut k
  rw [P.cut_eq k, ← P.induce_lower_sup h l, P.excess_within ⟨by legs, le_sup_left, sup_le inf_le_right l⟩ w, ← excess_sup_self S,
    sup_comm _ X, sup_assoc, sup_eq_right.2 w.lower, excess_sup_self S, inf_comm, P.excess_inf_upper h l (by legs)]

private theorem excess_prod {V : L} (d : Disjoint S T) (h : P.Within S X) (k : P.Within T V) (y : Lies (S ∪ T) Y) :
    excess (S ∪ T) (P.induce X ⊓ P.induce V) (P.cut Y) = excess (S ∪ T) (X ⊓ V) (Y ⊔ P.null (S ∪ T)) := by
  rw [← P.induce_mul d h k, P.excess_cut (.inf h.lies.mono k.lies.mono) (P.upper_union S T ▸ inf_le_inf h.upper k.upper) y]

theorem val_iSup (Z : σ → P.Sub) : (⨆ a, Z a).1 = P.lower .univ ⊔ ⨆ a, (Z a).1 := by
  have := P.induce_iSup (S := .univ) (fun a => lies_univ (Z a).1) fun a => (Z a).2.2
  simp only [induce_val] at this
  rw [← this]; exact congrArg (_ ⊔ ·) (inf_eq_left.2 (iSup_le fun a => (Z a).2.2))

theorem elements : ∃ (M : Type) (_ : AddCommGroup M) (e : BoundedLatticeHom P.Sub (AddSubgroup M)), Injective e := by
  let f (Z : P.Sub) := (elts Z.1).addSubgroupOf (elts (P.upper .univ))
  have m {X Y : L} (h : X ≤ Y) := OrderHomClass.mono (elts (L := L)) h
  let q := QuotientAddGroup.mk' (f ⊥)
  have s := QuotientAddGroup.mk'_surjective (f ⊥)
  have c (Z) : ((f Z).map q).comap q = f Z := AddSubgroup.comap_map_eq_self (by rw [QuotientAddGroup.ker_mk']; exact fun _ h => m Z.2.1 h)
  refine ⟨_, _, ⟨⟨⟨fun Z => (f Z).map q, fun X Y => ?_⟩, fun X Y => AddSubgroup.comap_injective s ?_⟩, ?_, QuotientAddGroup.map_mk'_self _⟩,
    fun X Y e => Subtype.ext (elements_injective₃ ?_)⟩
  · rw [← AddSubgroup.map_sup, ← AddSubgroup.addSubgroupOf_sup (m X.2.2) (m Y.2.2), ← map_sup]; rfl
  · rw [AddSubgroup.comap_inf, c, c, c]; exact congrArg (AddSubgroup.addSubgroupOf · _) (map_inf elts X.1 Y.1)
  · exact (congrArg _ (AddSubgroup.addSubgroupOf_self _)).trans (AddSubgroup.map_top_of_surjective _ s)
  · have := AddSubgroup.addSubgroupOf_inj.1 ((c X).symm.trans ((congrArg _ e).trans (c Y)))
    rwa [inf_eq_left.2 (m X.2.2), inf_eq_left.2 (m Y.2.2)] at this

instance legs [StrongSpans L] : Legs Λ P.Sub where
  finite := Legs.finite (L := L)
  elements := P.elements
  inf_sSup {s} X d := by
    rw [sSup_eq_iSup', iSup_subtype']; apply Subtype.ext
    change X.1 ⊓ (⨆ a : s, a.1).1 = _
    rw [val_iSup, val_iSup, inf_comm, sup_inf_assoc_of_le _ X.2.1, inf_comm, inf_iSup_directed X.1 (Y := fun a : s => a.1.1) d.directed_val]; rfl
  free_sSup {i s} h := by
    choose X w e using fun Z : s => P.exists_induce (S := {i}ᶜ) (Z := Z) fun j n => by simp_all
    rw [sSup_eq_iSup', ← iSup_congr e, ← P.induce_iSup (fun a => (w a).lies) fun a => (w a).upper]
    exact P.lies_induce (lies_iSup fun a => (w a).lies) (iSup_le fun a => (w a).upper) i (by simp)
  free_sInf {i s} h := by
    choose X w e using fun Z : s => P.exists_induce (S := {i}ᶜ) (Z := Z) fun j n => by simp_all
    rw [sInf_eq_iInf', ← iInf_congr e, ← P.induce_iInf w]
    exact P.lies_induce (P.within_iInf w).lies inf_le_left i (by simp)
  union i := top_unique <| by
    rw [← P.induce_upper {i}, ← sSup_finRank {i} (P.upper {i}), sSup_eq_iSup', P.induce_iSup (S := {i}) (fun a => a.2.1.lies) fun a => a.2.2]
    refine iSup_le fun ⟨F, f, l⟩ => le_sSup ⟨P.lies_induce f.lies l, ?_⟩
    rw [← cut_bot, P.excess_cut f.lies l Lines.lies_bot]; exact excess_ne_top _ _ _ f
  excess_empty := by
    rw [← P.induce_upper ∅, ← cut_bot, P.excess_cut (P.lies_upper _) le_rfl Lines.lies_bot]; simpa [upper, null] using Legs.excess_empty
  excess_eq_zero h k := by
    as_induce X h; as_induce Y k
    rw [P.excess_within h k, h.le_iff k, Legs.excess_eq_zero h.lies k.lies]
  excess_sup h k := by
    as_induce X h; as_induce Y k
    rw [← P.induce_sup h.lies h.upper k.lies k.upper, P.excess_within h k, P.excess_within (h.sup k) k, Legs.excess_sup h.lies k.lies]
  excess_inf h k := by
    as_induce X h; as_induce Y k
    rw [← h.induce_inf k, P.excess_within h k, P.excess_within h (h.inf k), Legs.excess_inf h.lies k.lies]
  excess_add h k z := by
    as_induce X h; as_induce Y k; as_induce Z z
    rw [k.le_iff h, z.le_iff k, P.excess_within h k, P.excess_within h z, P.excess_within k z]; exact Legs.excess_add h.lies k.lies z.lies
  excess_sSup {S s _} h k d := by
    as_cut Y k
    choose X w e using fun Z : s => P.exists_induce (h Z Z.2)
    have l a := (w a).lies; have u a := (w a).upper
    have d : Directed (· ≤ ·) X := by simpa only [Directed, ← e, (w _).le_iff (w _)] using d.directed_val
    rw [sSup_eq_iSup', iSup_subtype', ← iSup_congr e, ← P.induce_iSup l u, P.excess_cut (lies_iSup l) (iSup_le u) k, excess_iSup_left S d]
    exact iSup_congr fun a => by rw [← P.excess_cut (l a) (u a) k, e]
  excess_sInf {S s _} h k d := by
    as_induce X h
    choose Y w e using fun Z : s => P.exists_induce (k Z Z.2)
    have l a := (w a).lies
    have d : Directed (· ≥ ·) Y := by simpa only [Directed, ← e, ge_iff_le, (w _).le_iff (w _)] using d.directed_val
    rw [sInf_eq_iInf', iSup_subtype', ← iInf_congr e, ← P.induce_iInf w, P.excess_within h (P.within_iInf w),
      P.excess_inf_upper h.lies h.upper (lies_iInf l), excess_iInf_right S d h.lies]
    exact iSup_congr fun a => by rw [← P.excess_within h (w a), e]
  excess_mul {S T _ _ _ _} d h k h' k' := by
    as_induce X h; as_cut Y k
    as_induce X' h'; as_cut Y' k'
    rw [← P.cut_sup d k k', P.excess_prod d h h' (by legs), P.excess_cut h.lies h.upper k, P.excess_cut h'.lies h'.upper k', null_union,
      sup_sup_sup_comm, Legs.excess_mul d h.lies (by legs) h'.lies (by legs)]
  exists_span {R S _ _} d h k := by
    as_induce X h; as_cut K k
    obtain ⟨W, w, l, H⟩ := StrongSpans.out d h.lies (k.sup (P.lies_null S))
    refine ⟨P.cut W, P.lies_cut w, ?_, fun _ m a f η p => ?_⟩
    · rw [← P.cut_sup d w k, ← h.cut]; exact P.cut_le_cut (l.trans (sup_assoc ..).ge)
    obtain ⟨U, u, rfl⟩ := P.exists_induce a
    have a := u.lies
    rw [P.induce_le_cut_iff a u.upper w] at m
    rw [← cut_bot, P.excess_cut a u.upper Lines.lies_bot, bot_sup_eq, ← excess_sup_self R] at f
    obtain ⟨C, H⟩ := H (W ⊓ (U ⊔ P.null R)) inf_le_left (P.null R) (by legs) (by legs)
      (ne_top_of_le_ne_top f (excess_mono R inf_le_right le_rfl)) η p
    have m : U ≤ P.null R ⊔ W ⊓ (U ⊔ P.null R) := by rw [← sup_inf_assoc_of_le _ le_sup_right, sup_comm]; exact le_inf m le_sup_left
    refine ⟨C, fun {T _ _} t v z => ?_⟩
    as_induce V v; as_cut Z z
    have b := v.lies; have r := t.mono_left Set.subset_union_left
    rw [P.excess_prod r u v z, ← cut_bot, P.excess_cut b v.upper Lines.lies_bot, ← P.cut_sup (by grind) z k, P.excess_prod t h v (by legs)]
    simp only [null_union, bot_sup_eq]
    have H := H (Z := Z ⊔ (P.null R ⊔ P.null T)) t b (P.lies_null T) (by legs) (by order) (by order)
    refine le_trans ?_ (H.trans_eq (by congr 3; ac_rfl))
    rw [← excess_sup_self (R ∪ T) (X := W ⊓ _ ⊓ V)]
    refine excess_mono _ ((inf_le_inf_right V m).trans ?_) le_rfl
    rw [Exact.sup_inf R]; order

end

variable [StrongSpans L] [StrongSpans L']

theorem lies_iff : Lies S Z ↔ ∃ X, P.Within S X ∧ P.induce X = Z := ⟨P.exists_induce, fun ⟨_, h, e⟩ => e ▸ P.lies_induce h.lies h.upper⟩
theorem excess_induce (h : P.Within S X) (k : P.Within S Y) : excess S (P.induce X) (P.induce Y) = excess S X Y := P.excess_within h k

theorem span_cut (k : Lies S Y) (Z : P.Sub) : span S (P.cut Y) Z = P.cut (span S (Y ⊔ P.null S) Z.1) := by
  have key {W} (w : Lies Sᶜ W) : Z ≤ P.cut W ⊔ P.cut Y ↔ span S (Y ⊔ P.null S) Z.1 ≤ W ⊔ P.null Sᶜ := by
    rw [← P.cut_sup disjoint_compl_left w k, le_cut_iff, span_le_iff, sup_sup_sup_comm, sup_comm (P.null _), ← null_univ]
  refine le_antisymm (span_le ((key lies_span_compl).2 le_sup_left) (P.lies_cut lies_span_compl)) (le_sInf fun _ ⟨w, l⟩ => ?_)
  as_cut W w
  exact P.cut_le_cut ((key w).1 l)

theorem exists_hom (P' : Layers Λ L') (f : CompleteLatticeHom L L') (π : Equiv.Perm Λ) (b : ∀ i, f (P.bot i) = P'.bot (π i))
    (t : ∀ i, f (P.top i) = P'.top (π i)) (l : ∀ {S X}, Lies S X → Lies (π '' S) (f X))
    (x : ∀ {S X Y}, Lies S X → Lies S Y → excess (π '' S) (f X) (f Y) = excess S X Y) :
    ∃ g : CompleteLatticeHom P.Sub P'.Sub, (∀ Z, (g Z).1 = f Z.1) ∧ (∀ X, g (P.induce X) = P'.induce (f X)) ∧
      (∀ X, g (P.cut X) = P'.cut (f X)) ∧ ∀ {S X Y}, Lies S X → Lies S Y → excess (π '' S) (g X) (g Y) = excess S X Y := by
  have u (S) : f (P.upper S) = P'.upper (π '' S) := by simp only [upper, map_iInf, t, iInf_image]
  have n (S) : f (P.null S) = P'.null (π '' S) := by simp only [null, map_iSup, b, iSup_image]
  have v := Set.image_univ_of_surjective π.surjective
  have u' := v ▸ u .univ; have n' := v ▸ n .univ
  have o : f (P.lower .univ) = P'.lower .univ := by simp only [lower_eq, map_inf, u, n, v]
  let g (Z : P.Sub) : P'.Sub := ⟨f Z.1, o.ge.trans (OrderHomClass.mono f Z.2.1), (OrderHomClass.mono f Z.2.2).trans u'.le⟩
  have i (X) : g (P.induce X) = P'.induce (f X) := Subtype.ext (by simp only [g, induce, map_sup, map_inf, o, u'])
  have c (X) : g (P.cut X) = P'.cut (f X) := Subtype.ext (by simp only [g, cut, map_sup, map_inf, n', u'])
  refine ⟨⟨⟨g, fun s => ?_⟩, fun s => Subtype.ext ?_⟩, fun _ => rfl, i, c, fun {S _ _} h k => ?_⟩
  · have a := P.induce_iInf fun Z : s => ⟨lies_univ Z.1.1, Z.1.2.1, Z.1.2.2⟩
    have a' := P'.induce_iInf fun Z : s => ⟨lies_univ (g Z).1, (g Z).2.1, (g Z).2.2⟩
    simp only [induce_val] at a a'
    rw [sInf_image', sInf_eq_iInf', ← a, ← a', i, map_inf, map_iInf, u']
  · change f (sSup s).1 = (sSup (g '' s)).1
    rw [sSup_image', sSup_eq_iSup', val_iSup, val_iSup, map_sup, map_iSup, o]
  · as_induce X h; as_cut Y k
    refine (congrArg₂ (excess _) (i X) (c Y)).trans ((P'.excess_cut (l h.lies) (u S ▸ OrderHomClass.mono f h.upper) (l k)).trans ?_)
    rw [← n, ← map_sup, x h.lies (k.sup (P.lies_null S))]; exact (P.excess_cut h.lies h.upper k).symm

theorem exists_relabel (e : Relabel Λ L) (b : ∀ i, e.map (P.bot i) = P.bot (e.leg i)) (t : ∀ i, e.map (P.top i) = P.top (e.leg i)) :
    ∃ e' : Relabel Λ P.Sub, e'.leg = e.leg ∧ ∀ X, e'.map (P.induce X) = P.induce (e.map X) := by
  obtain ⟨g, v, i, c, x⟩ := P.exists_hom P ⟨⟨e.map, map_sInf _⟩, map_sSup e.map⟩ e.leg b t e.lies_iff.2 e.excess_eq
  replace c (X) : g (P.cut X) = P.cut (e.map X) := c X
  let m : P.Sub ≃o P.Sub := .ofSurjective (.ofMapLEIff g fun X Y => show (g X).1 ≤ (g Y).1 ↔ _ by rw [v, v]; exact e.map.le_iff_le)
    fun Z => ⟨P.induce (e.map.symm Z.1), (i _).trans ((congrArg _ (e.map.apply_symm_apply _)).trans (P.induce_val Z))⟩
  refine ⟨⟨e.leg, m, e.map.surjective.exists.trans (exists_congr fun X => and_congr e.free_iff ?_), x, fun h => ?_⟩, rfl, i⟩
  · rw [← c]; exact m.injective.eq_iff
  · as_cut X h; exact (c X).trans (congrArg _ (e.fixed h))

theorem exists_ext (P' : Layers Λ L') (f : Legs.Ext L L') (b : ∀ i, f (P.bot i) = P'.bot i) (t : ∀ i, f (P.top i) = P'.top i) :
    ∃ f' : Legs.Ext P.Sub P'.Sub, ∀ X, f' (P.induce X) = P'.induce (f X) := by
  obtain ⟨g, v, i, c, x⟩ := P.exists_hom P' f.1 1 b t (by simp [f.lies_iff]) (by simpa using @f.excess_eq)
  have s {S K} (Z) (k : Lies S K) : g (span S K Z) = span S (g K) (g Z) := by
    as_cut K k
    rw [P.span_cut k, c, c, P'.span_cut (f.lies_iff.2 k), f.map_span _ (by legs), v]; simp only [map_sup, null, map_iSup, b]
  refine ⟨⟨g, fun {S Z} => ⟨fun h => ?_, fun h => ?_⟩, by simpa using @x, s⟩, i⟩
  · have l : g (span Sᶜ ⊥ Z) ≤ g Z := by rw [s Z Lines.lies_bot]; exact span_le le_sup_left
    have l : span Sᶜ ⊥ Z ≤ Z := f.le_iff.1 ((v _).ge.trans (le_trans l (v _).le))
    rw [← l.antisymm (le_span _ _)]; exact lies_span_compl.mono
  · as_cut X h; exact c X ▸ P'.lies_cut (f.lies_iff.2 h)

end GaussianFoundations.Lines.Model.Layers
