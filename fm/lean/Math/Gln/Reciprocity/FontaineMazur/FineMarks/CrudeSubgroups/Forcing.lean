import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Domains

noncomputable section

open FontaineMazurTheory.Traces Filter

namespace FontaineMazurTheory.Fine.CrudeSubgroup

universe u

variable {I : Type u} {S : Scale I} {P : I → Points} (r : S.Ruler) (β : ∀ i, (P i).Pairing)

variable (S P) in
structure Floor where
  B : I → Type
  [group : ∀ i, AddCommGroup (B i)]
  [finite : ∀ i, Finite (B i)]
  D : Domain S P B

attribute [instance] Floor.group Floor.finite

structure Step (s : Floor S P) where
  next : Floor S P
  π : ∀ i, next.B i →+ s.B i
  cover : next.D.Cover s.D r β π

inductive Tower : Floor S P → Type (max u 1)
  | base (s) : Tower s
  | step {s} (t : Tower s) (c : Step r β s) : Tower c.next

structure Node where
  top : Floor S P
  tower : Tower r β top

variable {r β}

abbrev Node.child (t : Node r β) (c : Step r β t.top) : Node r β := ⟨c.next, t.tower.step c⟩

def Node.Below : Node r β → Node r β → Prop := Relation.ReflTransGen fun t t' => ∃ c, t.child c = t'

variable (r β) in
def generic : Filter (Node r β) where
  sets := {s | ∀ t : Node r β, ∃ t', t.Below t' ∧ ∀ t'', t'.Below t'' → t'' ∈ s}
  univ_sets t := ⟨t, .refl, by simp⟩
  sets_of_superset h le t := (h t).imp fun _ h => ⟨h.1, fun _ k => le (h.2 _ k)⟩
  inter_sets h k t :=
    let ⟨a, ha, h⟩ := h t
    let ⟨b, hb, k⟩ := k a
    ⟨b, .trans ha hb, fun _ l => ⟨h _ (.trans hb l), k _ l⟩⟩

theorem eventually_generic {p : Node r β → Prop}
    (h : ∀ᶠ t in generic r β, (∃ c, p (t.child c)) ∧ (p t → ∀ c, p (t.child c))) : ∀ᶠ t in generic r β, p t := by
  intro t
  obtain ⟨a, ha, h⟩ := h t
  obtain ⟨c, hc⟩ := (h a .refl).1
  refine ⟨_, .tail ha ⟨c, rfl⟩, fun b hb => ?_⟩
  induction hb with
  | refl => exact hc
  | tail hb e ih => obtain ⟨d, rfl⟩ := e; exact (h _ (.head ⟨c, rfl⟩ hb)).2 ih d

theorem exists_generic {p q : Node r β → Prop} (h : ∀ᶠ t in generic r β, q t) {t} (ht : p t)
    (step : ∀ t c, p t → p (t.child c)) : ∃ t, p t ∧ q t := by
  obtain ⟨a, ha, h⟩ := h t
  refine ⟨a, ?_, h a .refl⟩
  clear h
  induction ha with
  | refl => exact ht
  | tail _ e ih => obtain ⟨d, rfl⟩ := e; exact step _ _ ih

variable (r β) (A : I → Type) {B C V : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (V i)]

attribute [irreducible] generic

def generically {G : Type*} [AddCommGroup G] (p : G → Node r β → Prop) (zero : ∀ t, p 0 t)
    (sub : ∀ x y t, p x t → p y t → p (x - y) t) : AddSubgroup G :=
  .ofSub {x | ∀ᶠ t in generic r β, p x t} ⟨0, Eventually.of_forall (f := generic r β) zero⟩ fun x h y k => by
    simp only [Set.mem_setOf_eq, ← sub_eq_add_neg] at h k ⊢
    filter_upwards [h, k] with t using sub x y t

variable {r β} in
theorem mem_generically {G : Type*} [AddCommGroup G] {p zero sub} {x : G} :
    x ∈ generically r β p zero sub ↔ ∀ᶠ t in generic r β, p x t := .rfl

def names : AddSubgroup (∀ (t : Node r β) i, t.top.B i →+ A i) :=
  generically r β (fun x t => ∀ c i a, x (t.child c) i a = x t i (c.π i a)) (fun _ _ _ _ => rfl)
    fun _ _ _ h k c i a => congrArg₂ (· - ·) (h c i a) (k c i a)

def null : AddSubgroup (names r β A) :=
  generically r β (fun x t => ∀ i, ∀ a ∈ t.top.D.K i, x.1 t i a = 0) (fun _ _ _ _ => rfl)
    fun _ _ _ h k i a m => by simp [h i a m, k i a m]

def El := names r β A ⧸ null r β A

instance : AddCommGroup (El r β A) := inferInstanceAs (AddCommGroup (_ ⧸ _))

variable {r β A}

def cls : names r β A →+ El r β A := QuotientAddGroup.mk' _

theorem mk_surjective : Function.Surjective (cls : _ →+ El r β A) := QuotientAddGroup.mk_surjective

theorem mk_eq_zero {x : names r β A} : cls x = 0 ↔ ∀ᶠ t in generic r β, ∀ i, ∀ a ∈ t.top.D.K i, x.1 t i a = 0 :=
  QuotientAddGroup.eq_zero_iff (N := null r β A) x

theorem mk_eq_mk {x y : names r β A} :
    cls x = cls y ↔ ∀ᶠ t in generic r β, ∀ i, ∀ a ∈ t.top.D.K i, x.1 t i a = y.1 t i a := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  simp [sub_eq_zero]

theorem stable (x : names r β A) : ∀ᶠ t in generic r β, ∀ c i a, x.1 (t.child c) i a = x.1 t i (c.π i a) := x.2

def name (x : ∀ (t : Node r β) i, t.top.B i →+ A i)
    (h : ∀ᶠ t in generic r β, ∀ c i a, x (t.child c) i a = x t i (c.π i a)) : names r β A := ⟨x, h⟩

def push (f : ∀ i, A i →+ B i) : names r β A →+ names r β B :=
  .mk' (fun x => name (fun t i => (f i).comp (x.1 t i)) ((stable x).mono fun _ h c i a => congrArg (f i) (h c i a)))
    fun _ _ => by ext; simp [name]

@[simp] theorem push_apply (f : ∀ i, A i →+ B i) (x : names r β A) (t i a) : (push f x).1 t i a = f i (x.1 t i a) := rfl

variable (r β) in
def map (f : ∀ i, A i →+ B i) : El r β A →+ El r β B :=
  QuotientAddGroup.map (null r β A) (null r β B) (push f) fun _ h =>
    AddSubgroup.mem_comap.2 <| mem_generically.2 <| (mem_generically.1 h).mono fun _ h i a m => by simp [h i a m]

theorem map_mk (f : ∀ i, A i →+ B i) (x) : map r β f (cls x) = cls (push f x) := rfl

@[simp] theorem id_map (x : El r β A) : map r β (fun _ => .id _) x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x; rfl

@[simp] theorem comp_map (g : ∀ i, B i →+ C i) (f : ∀ i, A i →+ B i) (x) :
    map r β (fun i => (g i).comp (f i)) x = map r β g (map r β f x) := by
  obtain ⟨x, rfl⟩ := mk_surjective x; rfl

theorem add_map (f g : ∀ i, A i →+ B i) (x) : map r β (fun i => f i + g i) x = map r β f x + map r β g x := by
  obtain ⟨x, rfl⟩ := mk_surjective x; rfl

variable (r β) [∀ i, Finite (A i)] [∀ i, Finite (B i)]

def group (Z : ∀ i, (P i).Point (A i)) : AddSubgroup (El r β A) :=
  (generically r β (fun (x : names r β A) t => S.Arrow (fun i a => x.1 t i a) t.top.D.Z Z) (fun _ => .zero)
    fun _ _ _ h k => h.sub k).map cls

variable {r β} in
theorem mem_group {Z : ∀ i, (P i).Point (A i)} {e} : e ∈ group r β Z ↔
    ∃ x : names r β A, (∀ᶠ t in generic r β, S.Arrow (fun i a => x.1 t i a) t.top.D.Z Z) ∧ cls x = e := .rfl

theorem group_neg : (group r β fun i => (P i).neg (A i)) = ⊤ :=
  eq_top_iff.2 <| mk_surjective.forall.2 fun x _ => mem_group.2 ⟨x, .of_forall fun t => t.top.D.isCrudeSubgroupOn₂.to_neg _, rfl⟩

theorem map_mem_group (f : ∀ i, A i →+ B i) {Z Z'} (h : S.Arrow (fun i a => f i a) Z Z') {x} :
    x ∈ group r β Z → map r β f x ∈ group r β Z' := by
  simp only [mem_group]
  rintro ⟨x, hx, rfl⟩
  exact ⟨push f x, hx.mono fun _ k => k.trans h, rfl⟩

namespace Domain

def elements (D : Domain S P A) : AddSubgroup (El r β A) :=
  group r β D.Z ⊓ (map r β fun i => QuotientAddGroup.mk' (D.K i)).ker

variable {r β} {D : Domain S P A} {D' : Domain S P B} {f : ∀ i, A i →+ B i}

theorem mem_elements_iff {x : names r β A} : cls x ∈ D.elements r β ↔
    cls x ∈ group r β D.Z ∧ ∀ᶠ t in generic r β, ∀ i, ∀ a ∈ t.top.D.K i, x.1 t i a ∈ D.K i := by
  simp [elements, map_mk, mk_eq_zero]

theorem mem_elements {x : names r β A} (h : ∀ᶠ t in generic r β, t.top.D.Hom D (x.1 t)) : cls x ∈ D.elements r β :=
  mem_elements_iff.2 ⟨mem_group.2 ⟨x, h.mono fun _ h => h.arrow, rfl⟩, h.mono fun _ h => h.mem⟩

theorem exists_name {e} (h : e ∈ D.elements r β) : ∃ x, cls x = e ∧ ∀ᶠ t in generic r β, t.top.D.Hom D (x.1 t) := by
  obtain ⟨x, hx, rfl⟩ := mem_group.1 h.1
  exact ⟨x, rfl, ((mem_elements_iff.1 h).2.and hx).mono fun _ h => ⟨h.2, h.1⟩⟩

theorem Hom.map_mem (h : D.Hom D' f) {e} (m : e ∈ D.elements r β) : map r β f e ∈ D'.elements r β := by
  obtain ⟨x, rfl, hx⟩ := exists_name m
  exact mem_elements (x := push f x) (hx.mono fun _ k => k.trans h)

theorem mem_elements_ker {f : ∀ i, A i →+ V i} {e} : e ∈ (D.ker f).elements r β ↔ e ∈ D.elements r β ∧ map r β f e = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective e
  simp [mem_elements_iff, map_mk, mk_eq_zero, forall_and, and_assoc, ker]

theorem exists_fibre {f : ∀ i, A i →+ V i} {g} {x y} :
    (∃ z ∈ (D.fibre D' f g).elements r β, map r β (fun _ => .fst ..) z = x ∧ map r β (fun _ => .snd ..) z = y) ↔
      x ∈ D.elements r β ∧ y ∈ D'.elements r β ∧ map r β f x = map r β g y := by
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    refine ⟨(hom_fst ..).map_mem hz, (hom_snd ..).map_mem hz, ?_⟩
    obtain ⟨z, rfl, h⟩ := exists_name hz
    exact mk_eq_mk.2 (h.mono fun _ h i a m => ((mem_fibre ..).1 (h.mem i a m)).2.2)
  · rintro ⟨mx, my, e⟩
    obtain ⟨x, rfl, hx⟩ := exists_name mx
    obtain ⟨y, rfl, hy⟩ := exists_name my
    refine ⟨cls (name (fun t i => (x.1 t i).prod (y.1 t i))
      (((stable x).and (stable y)).mono fun _ h c i a => Prod.ext (h.1 c i a) (h.2 c i a))), mem_elements ?_, rfl, rfl⟩
    filter_upwards [hx, hy, mk_eq_mk.1 e] with t hx hy e
    exact ⟨hx.arrow.prod hy.arrow, fun i a m => (mem_fibre ..).2 ⟨hx.mem i a m, hy.mem i a m, e i a m⟩⟩

variable [∀ i, (β i).IsLocal]

theorem Cover.exists_lift (h : D.Cover D' r β f) {e} (m : e ∈ D'.elements r β) :
    ∃ w ∈ D.elements r β, map r β f w = e := by
  classical
  obtain ⟨x, rfl, hx⟩ := exists_name m
  let Lift (t : Node r β) w := t.top.D.Hom D w ∧ ∀ i, ∀ a ∈ t.top.D.K i, f i (w i a) = x.1 t i a
  obtain ⟨w, hw⟩ : ∃ w : ∀ (t : Node r β) i, t.top.B i →+ A i, ∀ t c, w (t.child c) =
      if Lift t (w t) then fun i => (w t i).comp (c.π i) else Classical.epsilon (Lift (t.child c)) :=
    ⟨fun t => Tower.rec (motive := fun s _ => ∀ i, s.B i →+ A i) 0 (fun t c w =>
      if Lift ⟨_, t⟩ w then fun i => (w i).comp (c.π i) else Classical.epsilon (Lift (.child ⟨_, t⟩ c))) t.tower,
      fun _ _ => rfl⟩
  have lift : ∀ᶠ t in generic r β, Lift t (w t) := eventually_generic <| by
    filter_upwards [hx, stable x] with t hx stable
    have keep (k : Lift t (w t)) (c) : Lift (t.child c) (w (t.child c)) := by
      rw [hw, if_pos k]
      exact ⟨c.cover.toHom.trans k.1, fun i a m => (k.2 i _ (c.cover.mem i a m)).trans (stable c i a).symm⟩
    let c : Step r β t.top := ⟨⟨_, t.top.D.fibre D (x.1 t) f⟩, _, h.fibre hx⟩
    refine ⟨⟨c, ?_⟩, keep⟩
    by_cases k : Lift t (w t)
    · exact keep k c
    rw [hw, if_neg k]
    exact Classical.epsilon_spec (p := Lift (t.child c))
      ⟨_, hom_snd t.top.D D (x.1 t) f, fun i a m => ((stable c i a).trans ((mem_fibre ..).1 m).2.2).symm⟩
  exact ⟨cls (name w (lift.mono fun t k c i a => by rw [hw, if_pos k]; rfl)), mem_elements (lift.mono fun _ h => h.1),
    mk_eq_mk.2 (lift.mono fun _ h => h.2)⟩

theorem Hom.cover (h : D.Hom D' f) (onto : ∀ e ∈ D'.elements r β, ∃ w ∈ D.elements r β, map r β f w = e) :
    D.Cover D' r β f := by
  have (s : Floor S P) : ∃ x, s.D.Hom D' x ∧ (s = ⟨B, D'⟩ → s.D.Cover D' r β x) := by
    obtain rfl | ne := eq_or_ne s ⟨B, D'⟩
    · exact ⟨_, D'.hom_id, fun _ => D'.cover_id r β⟩
    · exact ⟨0, ⟨.zero, fun _ _ _ => zero_mem _⟩, fun e => (ne e).elim⟩
  choose root hom cover using this
  let x : names r β B := name (fun t => Tower.rec (motive := fun s _ => ∀ i, s.B i →+ B i) root
    (fun _ c w i => (w i).comp (c.π i)) t.tower) (.of_forall fun _ _ _ _ => rfl)
  obtain ⟨w, mem, e⟩ := onto (cls x) <| mem_elements <| .of_forall fun ⟨s, t⟩ => by
    induction t with
    | base s => exact hom s
    | step t c ih => exact c.cover.toHom.trans ih
  obtain ⟨w, rfl, hw⟩ := exists_name mem
  obtain ⟨t, c, k, e⟩ := exists_generic (p := fun t => t.top.D.Cover D' r β (x.1 t)) (hw.and (mk_eq_mk.1 e))
    (t := ⟨_, .base ⟨B, D'⟩⟩) (cover _ rfl) fun _ c k => c.cover.trans k
  exact c.cancel k h e

end Domain

end FontaineMazurTheory.Fine.CrudeSubgroup
