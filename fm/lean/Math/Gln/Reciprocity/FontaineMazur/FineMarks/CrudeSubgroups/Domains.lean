import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Arrows
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.OrderedFieldApproximation
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.TestSubgroups

noncomputable section

open FontaineMazurTheory.Traces Real

namespace FontaineMazurTheory.Fine.CrudeSubgroup

variable {I : Type*} {S : Scale I} {P : I → Points} {A B C V : I → Type} [∀ i, AddCommGroup (A i)]
  [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, Finite (C i)] [∀ i, AddCommGroup (V i)]

omit [∀ i, Finite (A i)] in
theorem moderate_of_le {K L : ∀ i, AddSubgroup (A i)} (h : S.Moderate fun i => L i) (le : ∀ i, K i ≤ L i) :
    S.Moderate fun i => K i := h.of_injective _ fun i => AddSubgroup.inclusion_injective (le i)

variable (S P A) in
structure Domain where
  Z : ∀ i, (P i).Point (A i)
  K : ∀ i, AddSubgroup (A i)
  moderate : S.Moderate fun i => K i
  isCrudeSubgroupOn₂ : S.IsCrudeSubgroupOn (fun i => (K i).subtype) Z

namespace Domain

variable (D : Domain S P A) (D' : Domain S P B) (D'' : Domain S P C)

variable (P) in
@[simps] def ofSubgroup (K : ∀ i, AddSubgroup (A i)) (h : S.Moderate fun i => K i) : Domain S P A :=
  ⟨fun i => (P i).neg _, K, h, Scale.isCrudeSubgroup_neg.on _⟩

@[simps] def ker (f : ∀ i, A i →+ V i) : Domain S P A :=
  ⟨D.Z, fun i => D.K i ⊓ (f i).ker, moderate_of_le D.moderate fun _ => inf_le_left,
    D.isCrudeSubgroupOn₂.of_range _ fun _ a => ⟨⟨a, a.2.1⟩, rfl⟩⟩

@[simps] def prod : Domain S P fun i => A i × B i where
  Z i := (P i).sum (D.Z i) (D'.Z i)
  K i := (D.K i).prod (D'.K i)
  moderate :=
    have := D.moderate
    have := D'.moderate
    .of_injective inferInstance _ fun i => ((D.K i).prodEquiv (D'.K i)).injective
  isCrudeSubgroupOn₂ := (D.isCrudeSubgroupOn₂.sum D'.isCrudeSubgroupOn₂).of_range _ fun _ a => ⟨(⟨_, a.2.1⟩, ⟨_, a.2.2⟩), rfl⟩

def fibre (f : ∀ i, A i →+ V i) (g : ∀ i, B i →+ V i) : Domain S P fun i => A i × B i :=
  (D.prod D').ker fun i => (f i).comp (.fst ..) - (g i).comp (.snd ..)

@[simp] theorem mem_fibre {f : ∀ i, A i →+ V i} {g i a} :
    a ∈ (D.fibre D' f g).K i ↔ a.1 ∈ D.K i ∧ a.2 ∈ D'.K i ∧ f i a.1 = g i a.2 := by
  simp [fibre, AddSubgroup.mem_prod, sub_eq_zero, and_assoc]

structure Hom (f : ∀ i, A i →+ B i) : Prop where
  arrow : S.Arrow (fun i a => f i a) D.Z D'.Z
  mem : ∀ i, ∀ a ∈ D.K i, f i a ∈ D'.K i

theorem hom_id : D.Hom D fun _ => .id _ := ⟨D.isCrudeSubgroupOn₂.self, fun _ _ => id⟩

theorem hom_fst (f : ∀ i, A i →+ V i) (g) : (D.fibre D' f g).Hom D fun _ => .fst .. :=
  ⟨D.isCrudeSubgroupOn₂.self.fst, fun _ _ h => h.1.1⟩

theorem hom_snd (f : ∀ i, A i →+ V i) (g) : (D.fibre D' f g).Hom D' fun _ => .snd .. :=
  ⟨D'.isCrudeSubgroupOn₂.self.snd, fun _ _ h => h.1.2⟩

variable {D D' D''} in
theorem Hom.trans {f g} (h : D.Hom D' f) (k : D'.Hom D'' g) : D.Hom D'' fun i => (g i).comp (f i) :=
  ⟨h.arrow.trans k.arrow, fun i a m => k.mem i _ (h.mem i a m)⟩

variable (r : S.Ruler) (β : ∀ i, (P i).Pairing)

def dim : r.Dim := r.value fun i => (β i).pair ((P i).subgroupPointNoise (D.K i)) (D.Z i)

theorem dim_congr (F : Domain S P A) (e : D.Z = F.Z) (h : ∀ i a, a ∈ D.K i ↔ a ∈ F.K i) : D.dim r β = F.dim r β := by
  simp only [dim, e, fun i => AddSubgroup.ext (h i)]

theorem dim_ker_eq_zero {f : ∀ i, A i →+ V i} (h : ∀ i, ∀ a ∈ D.K i, f i a = 0 → a = 0) : (D.ker f).dim r β = 0 := by
  have e i : D.K i ⊓ (f i).ker = ⊥ := eq_bot_iff.2 fun a k => h i a k.1 k.2
  simp [dim, e]

@[simp] theorem dim_ker_id : (D.ker fun _ => .id _).dim r β = 0 := D.dim_ker_eq_zero r β fun _ _ _ => id

@[simp] theorem dim_prod : (D.prod D').dim r β = D.dim r β + D'.dim r β := by simp [dim, Points.subgroupPointNoise_prod]

@[simp] theorem dim_ker_fst (f : ∀ i, A i →+ V i) (g) :
    ((D.fibre D' f g).ker fun _ => .fst ..).dim r β = (D'.ker g).dim r β := by
  rw [dim_congr _ r β ((D.ker fun _ => .id _).prod (D'.ker g)) (by rfl) (by simp [AddSubgroup.mem_prod]; aesop)]
  simp

@[simp] theorem dim_ker_snd (f : ∀ i, A i →+ V i) (g) :
    ((D.fibre D' f g).ker fun _ => .snd ..).dim r β = (D.ker f).dim r β := by
  rw [dim_congr _ r β ((D.ker f).prod (D'.ker fun _ => .id _)) (by rfl) (by simp [AddSubgroup.mem_prod])]
  simp

structure Cover (f : ∀ i, A i →+ B i) : Prop extends D.Hom D' f where
  le : (D.ker f).dim r β + D'.dim r β ≤ D.dim r β

theorem cover_id : D.Cover D r β fun _ => .id _ := ⟨D.hom_id, by simp⟩

variable [∀ i, (β i).IsLocal] {D D' D''} {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}

theorem Hom.dim_le (h : D.Hom D' f) : D.dim r β ≤ (D.ker f).dim r β + D'.dim r β := by
  have le i : (D.K i).map (f i) ≤ D'.K i := AddSubgroup.map_le_iff_le_comap.2 (h.mem i)
  rw [dim, dim, dim, ← r.value_add]
  refine r.value_le_of_le ((h.arrow.short.mul_sqrt D.moderate.bounded).add (D'.isCrudeSubgroupOn₂.zero.short.mul_sqrt
    (D'.moderate.bounded.add (moderate_of_le D'.moderate le).bounded))) fun i => ?_
  have a := (β i).subgroupPointNoise_add_le (f i) (D.K i) ⊥ (D.Z i) (D'.Z i)
  have b := (β i).subgroupPointNoise_add_le (D'.K i).subtype ⊤ ((D.K i).map (f i)) 0 (D'.Z i)
  rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype, sup_eq_left.2 (le i), AddSubgroup.card_top] at b
  rw [AddSubgroup.card_bot, sup_bot_eq, AddMonoidHom.comap_bot] at a
  simp only [Points.subgroupPointNoise_bot, Points.Pairing.zero_pair, Points.Pairing.pair_zero, Nat.cast_one, log_one,
    add_zero, ker_K, ker_Z] at a b ⊢
  linarith

theorem Hom.dim_le_of_inj (h : D.Hom D' f) (inj : ∀ i, ∀ a ∈ D.K i, f i a = 0 → a = 0) : D.dim r β ≤ D'.dim r β := by
  simpa only [D.dim_ker_eq_zero r β inj, zero_add] using h.dim_le r β

theorem dim_ofSubgroup (K : ∀ i, AddSubgroup (A i)) (h : S.Moderate fun i => K i) :
    (ofSubgroup P K h).dim r β = r.value fun i => log (Nat.card (K i)) := by simp [dim]

theorem cover_range [S.Moderate A] (f : ∀ i, A i →+ B i) (h) :
    (ofSubgroup P (fun _ => ⊤) inferInstance).Cover (ofSubgroup P (fun i => (f i).range) h) r β f := by
  refine ⟨⟨.neg_neg _, fun _ a _ => ⟨a, rfl⟩⟩, ?_⟩
  rw [dim_congr _ r β (ofSubgroup P (fun i => (f i).ker) inferInstance) (by rfl) (by simp)]
  simp only [dim_ofSubgroup, ← r.value_add]
  refine r.value_mono fun i => ?_
  rw [← AddSubgroup.index_ker, ← logIndex, logIndex_eq, AddSubgroup.card_top, add_sub_cancel]

variable {r β}

theorem Cover.trans (h : D.Cover D' r β f) (k : D'.Cover D'' r β g) : D.Cover D'' r β fun i => (g i).comp (f i) := by
  refine ⟨h.toHom.trans k.toHom, ?_⟩
  have a := Hom.dim_le (D := D.ker fun i => (g i).comp (f i)) (D' := D'.ker g) (f := f) r β
    ⟨h.arrow, fun i a m => ⟨h.mem i a m.1, m.2⟩⟩
  rw [dim_congr (ker (ker _ _) _) r β (D.ker f) (by rfl) (by simp +contextual)] at a
  linarith [h.le, k.le]

theorem Cover.fibre {f} (k : D'.Cover D'' r β g) (h : D.Hom D'' f) : (D.fibre D' f g).Cover D r β fun _ => .fst .. := by
  refine ⟨hom_fst .., ?_⟩
  have a : _ ≤ (D.fibre D' f g).dim r β + _ := Hom.dim_le (D' := D'') r β
    ⟨h.arrow.fst.sub k.arrow.snd, fun i a m => sub_mem (h.mem i _ m.1) (k.mem i _ m.2)⟩
  simp only [dim_prod, dim_ker_fst] at a ⊢
  linarith [k.le]

theorem Cover.cancel {x} (c : D.Cover D'' r β x) (h : D.Hom D' f) (k : D'.Hom D'' g)
    (e : ∀ i, ∀ a ∈ D.K i, g i (f i a) = x i a) : D'.Cover D'' r β g := by
  refine ⟨k, ?_⟩
  let F := D.fibre (D'.ker g) f fun _ => .id _
  have a : _ ≤ F.dim r β + _ := Hom.dim_le (D' := D') r β
    ⟨h.arrow.fst.sub D'.isCrudeSubgroupOn₂.self.snd, fun i a m => sub_mem (h.mem i _ m.1) m.2.1⟩
  have b := Hom.dim_le_of_inj (D := F) (D' := D.ker x) (f := fun _ => .fst ..) r β
    ⟨D.isCrudeSubgroupOn₂.self.fst, by simp [F]; grind⟩ (by simp [F]; aesop)
  rw [dim_prod] at a
  linarith [c.le]

end Domain

end FontaineMazurTheory.Fine.CrudeSubgroup
