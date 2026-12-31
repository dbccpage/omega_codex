import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv
variable {K Ω Ω' : Lin} {ι : Type} [Finite ι] {G Γ : Type*} {s : G → Type} [∀ g, Finite (s g)] [Group Γ] [TopologicalSpace Γ] {X : Ω.Sub ι}

section
variable [Sited K] [Sited Ω] [Sited Ω'] {k F : SubField Ω} {j : PartialFieldEmb k Ω'} {A : ∀ g, Ω.Sub (s g)} {A' : ∀ g, Ω'.Sub (s g)}

theorem Specialises.le_rk_inf (h : Specialises j A A') (g) {C} (c : k C) : rk (A g ⊓ C) ≤ rk (A' g ⊓ j C) := by
  have e {L : Lin} (X Y : L.Sub (s g)) : X.prod X ⊓ Y.prod ⊥ = (X ⊓ Y).prod (⊥ : L.Sub (s g)) := rel_ext (by aesop)
  simpa only [j.map_prod c k.bot, j.map_bot, perm_one, e, rk_prod, rk_bot, add_zero] using h.le_prod 1 1 g g (k.prod c k.bot)

theorem Specialises.eq_const (h : Specialises j A A') {g} (c : k (A g)) : A' g = j (A g) :=
  eq_of_le_of_rk_le (inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by simpa [h.rk_eq] using h.le_rk_inf g c))) (by rw [j.rk_eq c, h.rk_eq])

theorem Specialises.trans' {B : ∀ g, Ω.Sub (s g)} (h : Specialises (.refl k) B A) (h' : Specialises j A A') : Specialises j B A' :=
  h.trans h' fun _ c => ⟨c, rfl⟩

theorem SameType.transfer_iff [Complete K] {i : SitedFieldEmbedding K Ω} {i' : SitedFieldEmbedding K Ω'} : SameType (i.transfer i') A A' ↔
    ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g : α → G) (C), rk (blockOf A' p g ⊓ i' C) = rk (blockOf A p g ⊓ i C) :=
  ⟨fun h _ _ p g C => by simpa using h p g _ (i.range_self C), by rintro h _ _ p g _ ⟨C, -, rfl⟩; simpa using h p g C⟩

theorem PPoint.Over.extends [Complete K] {x : PPoint F Ω'} {i : SitedFieldEmbedding K Ω} {i' : SitedFieldEmbedding K Ω'} (e : x.Over i i') : x.Extends (i.transfer i') :=
  ⟨i.range_le.2 fun _ _ => e.mem, by rintro _ _ _ ⟨C, -, rfl⟩; simpa using e.eq C⟩

theorem _root_.GaussianFoundations.Galois.PartialFieldEmb.exists_sup [Complete Ω'] (j : PartialFieldEmb k Ω') (σ : PartialFieldEmb F Ω')
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X C : Ω.Sub ι⦄, F X → k C → rk (σ X ⊓ j C) = rk (X ⊓ C)) :
    ∃ τ : PartialFieldEmb (k ⊔ F) Ω', (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → τ X = j X) ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X → τ X = σ X := by
  let A (X : F.Members) := X.2.1
  have m X : F (A X) := X.2.2
  have t : SameType j A fun X => σ (A X) := fun _ _ p g _ c =>
    (congrArg (fun Y => rk (Y ⊓ _)) (σ.toPPoint.map_blockOf m p g)).symm.trans (h (blockOf_mem m p g) c)
  have l : F ≤ t.extend.equalizer σ :=
    F.gen_members.ge.trans (SubField.gen_le.2 fun X => PartialFieldEmb.equalizer_apply.2 ⟨⟨k.adjoin_self A X, m X⟩, t.extend_gen X⟩)
  exact ⟨t.extend.restrict (sup_le_sup_left F.gen_members.ge k), t.extend_const, fun x => (PartialFieldEmb.equalizer_apply.1 (l x)).2⟩

theorem _root_.GaussianFoundations.Galois.PartialFieldEmb.exists_iSup [Complete Ω'] {I : Type*} [Nonempty I] {F : I → SubField Ω} (σ : ∀ i, PartialFieldEmb (F i) Ω')
    (d : Directed (fun i n : I => F i ≤ (σ n).equalizer (σ i)) id) :
    ∃ τ : PartialFieldEmb (⨆ i, F i) Ω', ∀ {ι : Type} [Finite ι] (i) {X : Ω.Sub ι}, F i X → τ X = σ i X := by
  have d' : Directed (· ≤ ·) fun i => (F i).toClass := fun a b => (d a b).imp fun _ h => ⟨fun _ _ _ x => (h.1 x).1.1, fun _ _ _ x => (h.2 x).1.1⟩
  let m : Matching Ω Ω' :=
    { Rel X Y := ∃ i, F i X ∧ σ i X = Y
      top := by simp
      inf := by
        rintro _ _ X Y _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        obtain ⟨n, p, q⟩ := d a b
        obtain ⟨⟨x, -⟩, p⟩ := PartialFieldEmb.equalizer_apply.1 (p x)
        obtain ⟨⟨y, -⟩, q⟩ := PartialFieldEmb.equalizer_apply.1 (q y)
        exact ⟨n, (F n).inf x y, ((σ n).map_inf x y).trans (congrArg₂ _ p q)⟩
      map := by rintro _ _ _ _ f X _ ⟨a, x, rfl⟩; exact ⟨a, (F a).map x, (σ a).map_map f x⟩
      comap := by rintro _ _ _ _ f X _ ⟨a, x, rfl⟩; exact ⟨a, (F a).comap x, (σ a).map_comap f x⟩
      rk_eq := by rintro _ _ X _ ⟨a, x, rfl⟩; exact (σ a).rk_eq x }
  obtain ⟨φ, e⟩ := m.exists_pEmb (P := ⨆ i, (F i).toClass) (iSup_le fun i _ _ _ x => ⟨_, i, x, rfl⟩)
  have e {ι : Type} [Finite ι] (i) {X : Ω.Sub ι} (x : F i X) : φ.closure X = σ i X :=
    (φ.closure_apply (le_iSup (fun i => (F i).toClass) i x)).trans (e ⟨i, x, rfl⟩)
  refine ⟨⟨φ.closure.restrict (SubField.iSup_toClass F).le, fun p X x => ?_⟩, e⟩
  refine PartialRankEmbedding.ext_closure (φ.closure.comp ((perm p).toPartialRankEmbedding _) (by simp [← SubField.iSup_toClass])) ((perm p).compPEmb φ.closure)
    (fun X x => ?_) ((SubField.iSup_toClass F).le x)
  obtain ⟨i, x⟩ := (Class.iSup_apply d').1 x
  change φ.closure (perm p X) = perm p (φ.closure X)
  rw [e i x, e i ((F i).perm_mem p x), (σ i).map_perm p x]

structure PAction (Γ : Type*) [Group Γ] [TopologicalSpace Γ] (F : SubField Ω) where
  toFun : Γ → PartialFieldEmb F Ω
  mem {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : F X → F (toFun g X)
  one_apply {ι : Type} [Finite ι] {X : Ω.Sub ι} : F X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (g h) {X : Ω.Sub ι} : F X → toFun (g * h) X = toFun h (toFun g X)
  continuous {ι : Type} [Finite ι] {X : Ω.Sub ι} : F X → Continuous fun g => toFun g X

instance : CoeFun (PAction Γ F) fun _ => Γ → PartialFieldEmb F Ω := ⟨PAction.toFun⟩

namespace PAction

def ofAction (ρ : Action Γ Ω) (m : ∀ g, F ≤ F.preimage (ρ g)) : PAction Γ F :=
  ⟨fun g => (ρ g).toPartialFieldEmb F, fun g _ x => m g x, fun _ => ρ.one_apply _, fun g h _ _ => ρ.mul_apply g h _, fun _ => ρ.continuous _⟩

protected def trivial (Γ : Type*) [Group Γ] [TopologicalSpace Γ] (k : SubField Ω) : PAction Γ k :=
  ⟨fun _ => .refl k, fun _ _ x => x, fun _ => rfl, fun _ _ _ _ => rfl, fun _ => continuous_const⟩

@[simp] theorem ofAction_apply (ρ : Action Γ Ω) (m g) : ofAction (F := F) ρ m g X = ρ g X := rfl
@[simp] theorem trivial_apply (g) : PAction.trivial Γ k g = .refl k := rfl

variable (ρ : PAction Γ k)

@[simp] theorem inv_apply_apply (g) (x : k X) : ρ g⁻¹ (ρ g X) = X := by rw [← ρ.mul_apply _ _ x, mul_inv_cancel, ρ.one_apply x]
@[simp] theorem apply_inv_apply (g) (x : k X) : ρ g (ρ g⁻¹ X) = X := by rw [← ρ.mul_apply _ _ x, inv_mul_cancel, ρ.one_apply x]

def fixedBy (S : Set Γ) : SubField Ω := k ⊓ ⨅ g ∈ S, (ρ g).equalizer (.refl k)

@[simp] theorem fixedBy_apply {S : Set Γ} : ρ.fixedBy S X ↔ k X ∧ ∀ g ∈ S, ρ g X = X := by simp +contextual [fixedBy]

theorem exists_adjoin [Complete Ω] {A : G → Ω.Sub ι} (a : Γ → G → G) (one : ∀ x, A (a 1 x) = A x)
    (mul : ∀ g h x, A (a (g * h) x) = A (a h (a g x))) (c : ∀ x, Continuous fun g => A (a g x)) (t : ∀ g, SameType (ρ g) A fun x => A (a g x)) :
    ∃ τ : PAction Γ (k.adjoin A), (∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, k X → τ g X = ρ g X) ∧ ∀ g x, τ g (A x) = A (a g x) := by
  have e g x : (t g).extend (A x) = A (a g x) := (t g).extend_gen x
  have m g ⦃κ : Type⦄ [Finite κ] ⦃X : Ω.Sub κ⦄ : k.adjoin A X → k.adjoin A ((t g).extend X) :=
    PartialFieldEmb.mem_of_adjoin _ (fun X x => (t g).extend_const x ▸ SubField.adjoin_const (ρ.mem g x)) fun x => e g x ▸ k.adjoin_self A _
  refine ⟨⟨fun g => (t g).extend, fun g _ x => m g x, PartialFieldEmb.ext_adjoin _ (.refl _) (fun X x => by simp [x, ρ.one_apply]) (by simp [e, one]),
    fun g h _ => PartialFieldEmb.ext_adjoin _ ((t h).extend.comp _ (m g)) (fun X x => by simp [x, ρ.mem, ρ.mul_apply]) (by simp [e, mul]),
    PartialFieldEmb.continuous_adjoin _ (fun X x => by simp [x, ρ.continuous]) (by simpa [e])⟩, fun g _ => (t g).extend_const, e⟩

end PAction
end

variable [Tensor Ω] {F : SubField Ω}

def PAction.toAction (ρ : PAction Γ F) : Action Γ F.lin where
  toFun g := (ρ g).toSitedFieldEmbedding.codRestrict F fun _ _ X => ρ.mem g (F.incl_mem X)
  one_apply X := F.incl.eq_iff.1 ((SitedFieldEmbedding.incl_codRestrict ..).trans (ρ.one_apply (F.incl_mem X)))
  mul_apply g h X := show F.toLin (ρ _ (F.incl X)) = F.toLin (ρ h (F.incl (F.toLin (ρ g (F.incl X))))) by simp [ρ.mem, ρ.mul_apply]
  continuous X := F.toLin.continuous (fun g => ρ.mem g (F.incl_mem X)) (ρ.continuous (F.incl_mem X))

@[simp] theorem PAction.incl_toAction (ρ : PAction Γ F) (g) (X : F.lin.Sub ι) : F.incl (ρ.toAction g X) = ρ g (F.incl X) :=
  F.incl_toLin (ρ.mem g (F.incl_mem X))

end Maass
