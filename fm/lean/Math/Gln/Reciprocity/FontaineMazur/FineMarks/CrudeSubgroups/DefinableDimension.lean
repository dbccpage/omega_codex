import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Maps

noncomputable section

open FontaineMazurTheory.Traces Function AddSubgroup

namespace FontaineMazurTheory.Fine.Elements

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β)
  {A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]

class IsDef (X : AddSubgroup (E.El A)) : Prop where
  out : E.Definable' X

class IsDefHom (u : E.El A →+ E.El B) : Prop where
  graph : E.IsDef (E.graph u)

attribute [instance] IsDefHom.graph

def entropy (A : I → Type) : E.Dim := E.value fun i => Real.log (Nat.card (A i))

def rank (u : E.El A →+ E.El B) : E.Dim := E.dim u.range

variable (X X' : AddSubgroup (E.El A)) (Y : AddSubgroup (E.El B)) (u u' : E.El A →+ E.El B) (v : E.El B →+ E.El C)
  [hX : E.IsDef X] [hX' : E.IsDef X'] [hY : E.IsDef Y] [E.IsDefHom u] [E.IsDefHom u'] [E.IsDefHom v]

theorem isDef_of_iff {Z : AddSubgroup (E.El A)} (h : ∀ x, x ∈ X ↔ x ∈ Z) : E.IsDef Z := AddSubgroup.ext h ▸ hX

theorem isDefHom_of_eq {w : E.El A →+ E.El B} (h : ∀ x, u x = w x) : E.IsDefHom w := AddMonoidHom.ext h ▸ ‹_›

instance : E.IsDef (X ⊓ X') :=
  E.isDef_of_iff _ (hX := ⟨E.inf_comap' (fun _ => .id _) hX.out hX'.out⟩) (by simp)

local instance isDef_map_map (f : ∀ i, A i →+ B i) : E.IsDef (X.map (E.map f)) := ⟨(E.map' f hX.out).1⟩

variable {X X'} in
theorem dim_lt (h : X < X') : E.dim X < E.dim X' := E.dim_lt' hX.out hX'.out h

variable {X X'} in
theorem dim_mono (h : X ≤ X') : E.dim X ≤ E.dim X' := h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (E.dim_lt h).le

variable {X X'} in
theorem eq_of_le_of_dim_le (h : X ≤ X') (k : E.dim X' ≤ E.dim X) : X = X' :=
  h.eq_of_not_lt fun lt => (E.dim_lt lt).not_ge k

theorem le_iff_dim_le : X ≤ X' ↔ E.dim X ≤ E.dim (X ⊓ X') :=
  ⟨fun h => by rw [inf_eq_left.2 h], fun h => inf_eq_left.1 (E.eq_of_le_of_dim_le inf_le_left h)⟩

variable [a : S.Moderate A] [S.Moderate B] [S.Moderate C]

private theorem top' : E.Definable' (⊤ : AddSubgroup (E.El A)) ∧ E.dim (⊤ : AddSubgroup (E.El A)) = E.entropy A := by
  have := a.finite
  have h := E.group' (Scale.isCrudeSubgroup_neg.on fun i => .id (A i))
  have e i : (AddMonoidHom.id (A i)).range = ⊤ := AddMonoidHom.range_eq_top.2 surjective_id
  simpa [e, Points.norm_neg_sq, entropy] using h

instance : E.IsDef (⊤ : AddSubgroup (E.El A)) := ⟨E.top'.1⟩

@[simp] theorem dim_top : E.dim (⊤ : AddSubgroup (E.El A)) = E.entropy A := E.top'.2

instance : E.IsDef (⊥ : AddSubgroup (E.El A)) :=
  E.isDef_of_iff (.map (E.map fun i => (0 : A i →+ A i)) ⊤) (by simp [eq_comm])

local instance isDef_comap_map (f : ∀ i, A i →+ B i) : E.IsDef (Y.comap (E.map f)) :=
  E.isDef_of_iff _ (hX := ⟨E.inf_comap' f E.top'.1 hY.out⟩) (by simp)

instance : E.IsDef (X.map u) :=
  E.isDef_of_iff (.map (E.map fun _ => .snd _ _) (X.comap (E.map fun _ => .fst _ _) ⊓ E.graph u))
    (by simp [E.exists_pair])

instance : E.IsDef (Y.comap u) :=
  E.isDef_of_iff (.map (E.map fun _ => .fst _ _) (Y.comap (E.map fun _ => .snd _ _) ⊓ E.graph u))
    (by simp [E.exists_pair])

instance : E.IsDef u.ker := E.isDef_of_iff (.comap u ⊥) (by simp)

instance : E.IsDef u.range := E.isDef_of_iff (.map u ⊤) (by simp)

instance (f : ∀ i, A i →+ B i) : E.IsDefHom (E.map f) :=
  ⟨E.isDef_of_iff (.map (E.map fun i => (AddMonoidHom.id _).prod (f i)) ⊤) (by simp [E.forall_pair])⟩

instance : E.IsDefHom (E.fst (A := A) (B := B)) := by unfold fst; infer_instance

instance : E.IsDefHom (E.snd (A := A) (B := B)) := by unfold snd; infer_instance

instance : E.IsDefHom (.id (E.El A)) := E.isDefHom_of_eq (E.map fun _ => .id _) (by simp)

instance : E.IsDefHom (0 : E.El A →+ E.El B) := E.isDefHom_of_eq (E.map fun _ => 0) (by simp)

instance : E.IsDef (E.prod X Y) := by unfold prod; infer_instance

instance : E.IsDef (X ⊔ X') :=
  E.isDef_of_iff ((E.prod X X').map (E.map fun _ => .fst _ _ + .snd _ _)) (by simp [E.exists_pair, mem_sup, and_assoc])

instance (w : E.El A →+ E.El C) [E.IsDefHom w] : E.IsDefHom (E.both u w) :=
  ⟨E.isDef_of_iff ((E.graph u).comap (E.map fun _ => .prodMap (.id _) (.fst _ _)) ⊓
    (E.graph w).comap (E.map fun _ => .prodMap (.id _) (.snd _ _))) (by simp [E.forall_pair])⟩

instance : E.IsDefHom (v.comp u) :=
  ⟨E.isDef_of_iff (.map (E.map fun i => .prodMap (.id (A i)) (.snd (B i) (C i)))
    ((E.graph u).comap (E.map fun _ => .prodMap (.id _) (.fst _ _)) ⊓ (E.graph v).comap E.snd))
    (by simp [E.forall_pair, E.exists_pair])⟩

instance : E.IsDefHom (u + u') :=
  E.isDefHom_of_eq ((E.map fun _ => .fst _ _ + .snd _ _).comp (E.both u u')) (by simp)

instance : E.IsDefHom (-u) := E.isDefHom_of_eq ((E.map fun _ => -.id _).comp u) (by simp)

instance : E.IsDefHom (u - u') := by rw [sub_eq_add_neg]; infer_instance

instance {J : Type*} (s : Finset J) (u : J → E.El A →+ E.El B) [h : ∀ j, E.IsDefHom (u j)] :
    E.IsDefHom (∑ j ∈ s, u j) :=
  Finset.sum_induction _ _ (fun _ _ _ _ => inferInstance) inferInstance fun j _ => h j

instance {J : Type*} (s : Finset J) (X : J → AddSubgroup (E.El A)) [h : ∀ j, E.IsDef (X j)] : E.IsDef (s.sup X) :=
  Finset.sup_induction (p := E.IsDef) inferInstance (fun _ _ _ _ => inferInstance) fun j _ => h j

instance {J : Type*} (s : Finset J) (X : J → AddSubgroup (E.El A)) [h : ∀ j, E.IsDef (X j)] : E.IsDef (s.inf X) :=
  Finset.inf_induction (p := E.IsDef) inferInstance (fun _ _ _ _ => inferInstance) fun j _ => h j

instance {J : Type*} [Finite J] (X : J → AddSubgroup (E.El A)) [∀ j, E.IsDef (X j)] : E.IsDef (⨆ j, X j) := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup]; infer_instance

instance {J : Type*} [Finite J] (X : J → AddSubgroup (E.El A)) [∀ j, E.IsDef (X j)] : E.IsDef (⨅ j, X j) := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]; infer_instance

instance {J : Type} [Finite J] (j : J) : E.IsDefHom (E.proj (A := A) j) := by unfold proj; infer_instance

open Classical in
instance {J : Type} [Fintype J] (u : J → E.El A →+ E.El B) [∀ j, E.IsDefHom (u j)] : E.IsDefHom (E.each u) :=
  E.isDefHom_of_eq (∑ j, (E.map fun i => .single (fun _ => B i) j).comp (u j)) (by simp [tuple])

@[simp] theorem dim_bot : E.dim (⊥ : AddSubgroup (E.El A)) = 0 := by
  simpa using (E.map' (fun i => .id (A i)) (IsDef.out (X := ⊥))).2

theorem dim_nonneg : 0 ≤ E.dim X := by simpa using E.dim_mono (bot_le (a := X))

theorem dim_le : E.dim X ≤ E.entropy A := by simpa using E.dim_mono (le_top (a := X))

theorem dim_nonpos_iff : E.dim X ≤ 0 ↔ X = ⊥ := by simpa using (E.le_iff_dim_le X ⊥).symm

theorem le_dim_iff : E.entropy A ≤ E.dim X ↔ X = ⊤ := by simpa using (E.le_iff_dim_le ⊤ X).symm

theorem dim_graph_inf : E.dim (E.graph u ⊓ X.comap E.fst) = E.dim X := by
  rw [← (E.map' (fun _ => .fst _ _) (IsDef.out (X := E.graph u ⊓ X.comap E.fst))).2, ← add_zero (E.dim X),
    ← E.dim_bot (A := fun i => A i × B i)]
  congr 2
  · ext; simp [E.exists_pair]
  · simp +contextual [eq_bot_iff_forall, E.forall_pair]

@[simp] theorem dim_graph : E.dim (E.graph u) = E.entropy A := by simpa using E.dim_graph_inf ⊤ u

theorem dim_map_add : E.dim (X.map u) + E.dim (X ⊓ u.ker) = E.dim X := by
  rw [← E.dim_graph_inf X u, ← E.dim_graph_inf (X ⊓ u.ker) u,
    ← (E.map' (fun _ => .snd _ _) (IsDef.out (X := E.graph u ⊓ X.comap E.fst))).2]
  congr 2 <;> ext <;> simp [E.exists_pair] <;> grind

theorem dim_map_le : E.dim (X.map u) ≤ E.dim X := by linarith [E.dim_map_add X u, E.dim_nonneg (X ⊓ u.ker)]

theorem le_dim_map_iff : E.dim X ≤ E.dim (X.map u) ↔ ∀ x ∈ X, u x = 0 → x = 0 := by
  rw [← E.dim_map_add X u, add_le_iff_nonpos_right, dim_nonpos_iff]
  simp [eq_bot_iff_forall]

theorem dim_map (h : ∀ x ∈ X, u x = 0 → x = 0) : E.dim (X.map u) = E.dim X :=
  (E.dim_map_le X u).antisymm ((E.le_dim_map_iff X u).2 h)

theorem dim_le_of_injOn (mem : ∀ x ∈ X, u x ∈ Y) (inj : ∀ x ∈ X, u x = 0 → x = 0) : E.dim X ≤ E.dim Y :=
  (E.dim_map X u inj).ge.trans (E.dim_mono (map_le_iff_le_comap.2 mem))

theorem dim_le_of_surjOn (onto : ∀ y ∈ Y, ∃ x ∈ X, u x = y) : E.dim Y ≤ E.dim X :=
  (E.dim_mono (X' := X.map u) onto).trans (E.dim_map_le X u)

theorem dim_eq_of_bijOn (mem : ∀ x ∈ X, u x ∈ Y) (inj : ∀ x ∈ X, u x = 0 → x = 0)
    (onto : ∀ y ∈ Y, ∃ x ∈ X, u x = y) : E.dim X = E.dim Y :=
  (E.dim_le_of_injOn X Y u mem inj).antisymm (E.dim_le_of_surjOn X Y u onto)

theorem surjOn_of_injOn (mem : ∀ x ∈ X, u x ∈ Y) (inj : ∀ x ∈ X, u x = 0 → x = 0) (le : E.dim Y ≤ E.dim X) :
    ∀ y ∈ Y, ∃ x ∈ X, u x = y :=
  (E.eq_of_le_of_dim_le (X := X.map u) (map_le_iff_le_comap.2 mem) (le.trans (E.dim_map X u inj).ge)).ge

theorem dim_comap : E.dim (Y.comap u) = E.dim (u.range ⊓ Y) + E.dim u.ker := by
  rw [← E.dim_map_add _ u, map_comap_eq, inf_eq_right.2 (ker_le_comap u Y)]

@[simp] theorem dim_prod : E.dim (E.prod X Y) = E.dim X + E.dim Y := by
  rw [← E.dim_map_add (E.prod X Y) E.fst, E.dim_eq_of_bijOn (E.prod X Y ⊓ E.fst.ker) Y E.snd] <;>
    try simp +contextual [E.forall_pair, E.exists_pair]
  congr 1
  ext x
  simpa [E.exists_pair] using fun _ => ⟨0, Y.zero_mem⟩

theorem dim_sup_add_dim_inf : E.dim (X ⊔ X') + E.dim (X ⊓ X') = E.dim X + E.dim X' := by
  rw [← E.dim_prod X X', ← E.dim_map_add (E.prod X X') (E.fst + E.snd)]
  congr 1
  · congr 1; ext; simp [E.exists_pair, mem_sup, and_assoc]
  · refine .symm (E.dim_eq_of_bijOn _ _ E.fst ?_ ?_ ?_) <;>
      simp [E.forall_pair, E.exists_pair, add_eq_zero_iff_neg_eq] <;> aesop

theorem dim_sup_le : E.dim (X ⊔ X') ≤ E.dim X + E.dim X' := by
  linarith [E.dim_sup_add_dim_inf X X', E.dim_nonneg (X ⊓ X')]

@[simp] theorem entropy_prod : (E.entropy fun i => A i × B i) = E.entropy A + E.entropy B := by
  simpa [prod] using E.dim_prod (A := A) (B := B) ⊤ ⊤

@[simp] theorem entropy_pi (A : I → Type) (J : Type) [Finite J] :
    (E.entropy fun i => J → A i) = Nat.card J * E.entropy A := by simp [entropy, Nat.card_fun]

theorem rank_add_dim_ker : E.rank u + E.dim u.ker = E.entropy A := by
  simpa [rank, AddMonoidHom.range_eq_map] using E.dim_map_add ⊤ u

theorem rank_nonneg : 0 ≤ E.rank u := E.dim_nonneg _

theorem rank_nonpos_iff : E.rank u ≤ 0 ↔ u = 0 := (E.dim_nonpos_iff _).trans AddMonoidHom.range_eq_bot_iff

@[simp] theorem rank_zero : E.rank (0 : E.El A →+ E.El B) = 0 := by simp [rank]

theorem rank_le_of_ker_le (w : E.El A →+ E.El C) [E.IsDefHom w] (h : ∀ x, w x = 0 → u x = 0) :
    E.rank u ≤ E.rank w := by
  linarith [E.rank_add_dim_ker u, E.rank_add_dim_ker w, E.dim_mono (X := w.ker) (X' := u.ker) h]

@[simp] theorem rank_neg : E.rank (-u) = E.rank u :=
  le_antisymm (E.rank_le_of_ker_le _ _ (by simp)) (E.rank_le_of_ker_le _ _ (by simp))

theorem rank_add_le : E.rank (u + u') ≤ E.rank u + E.rank u' :=
  (E.dim_mono (by rintro _ ⟨x, rfl⟩; exact add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)).trans (E.dim_sup_le u.range u'.range)

theorem rank_sub_le : E.rank (u - u') ≤ E.rank u + E.rank u' := by
  simpa [sub_eq_add_neg] using E.rank_add_le u (-u')

theorem rank_comp_le_left : E.rank (v.comp u) ≤ E.rank v := E.dim_mono fun _ ⟨x, h⟩ => ⟨u x, h⟩

theorem rank_comp_le_right : E.rank (v.comp u) ≤ E.rank u := E.rank_le_of_ker_le _ _ (by simp +contextual)

theorem dim_ker_map (f : ∀ i, A i →+ B i) : E.dim (E.map f).ker = E.value fun i => Real.log (Nat.card (f i).ker) := by
  have h := E.rank_add_dim_ker (E.map fun i => (f i).ker.subtype)
  rwa [(AddMonoidHom.ker_eq_bot_iff _).2 (E.map_injective fun _ => subtype_injective _), dim_bot, add_zero, rank,
    E.range_map_eq_ker (g := f) (by simp)] at h

theorem rank_map (f : ∀ i, A i →+ B i) : E.rank (E.map f) = E.value fun i => Real.log (Nat.card (f i).range) := by
  rw [rank, E.range_map_eq_ker (g := fun i => QuotientAddGroup.mk' (f i).range) (by simp), dim_ker_map]
  simp only [QuotientAddGroup.ker_mk']

theorem exists_hom (w : E.El A →+ E.El C) [E.IsDefHom w] (one : ∀ x ∈ X, u x = 0 → w x = 0)
    (onto : ∀ y, ∃ x ∈ X, u x = y) : ∃ v : E.El B →+ E.El C, E.IsDefHom v ∧ ∀ x ∈ X, v (u x) = w x := by
  choose s mem hs using onto
  have key (x) (h : x ∈ X) : w (s (u x)) = w x := by
    simpa [sub_eq_zero] using one _ (X.sub_mem (mem (u x)) h) (by simp [hs])
  refine ⟨.mk' (fun y => w (s y)) fun a b => by simpa [hs] using key _ (X.add_mem (mem a) (mem b)),
    ⟨E.isDef_of_iff (X.map (E.both u w)) ?_⟩, key⟩
  simp [E.forall_pair]
  grind

theorem exists_hom_of_dim (w : E.El A →+ E.El C) [E.IsDefHom w] (full : E.entropy B ≤ E.dim X)
    (miss : E.dim (X ⊓ u.ker) ≤ 0) (inj : ∀ x, u x = 0 → w x = 0 → x = 0) :
    ∃ v : E.El B →+ E.El C, E.IsDefHom v ∧ ∀ x, x ∈ X ↔ v (u x) = w x := by
  have one (x) (h : x ∈ X) (k : u x = 0) : x = 0 := ((E.dim_nonpos_iff _).1 miss).le ⟨h, k⟩
  have onto y := E.surjOn_of_injOn X ⊤ u (by simp) one (by simpa) y trivial
  obtain ⟨v, hv, h⟩ := E.exists_hom X u w (fun x h k => by simp [one x h k]) onto
  refine ⟨v, hv, fun x => ⟨h x, fun e => ?_⟩⟩
  obtain ⟨y, hy, k⟩ := onto (u x)
  rwa [sub_eq_zero.1 (inj (x - y) (by simp [k]) (by simp [← e, ← h y hy, k]))]

theorem exists_eq_graph (X : AddSubgroup (E.El fun i => A i × B i)) [E.IsDef X] (full : E.entropy A ≤ E.dim X)
    (miss : E.dim (X ⊓ E.fst.ker) ≤ 0) : ∃ u, E.IsDefHom u ∧ X = E.graph u :=
  (E.exists_hom_of_dim X E.fst E.snd full miss (by simp +contextual [E.forall_pair])).imp
    fun _ h => ⟨h.1, AddSubgroup.ext h.2⟩

end FontaineMazurTheory.Fine.Elements
