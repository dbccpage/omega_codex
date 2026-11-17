import WitnessedDifference.LocatedCellPrices

/-!
# TwonessSupply: two distinct points are supplied, and where the supply can enter

New statements, core only. No legacy Lean is reconstructed here. The question is the one
the Codex spine records as missing on its first rung: a derivation of two distinct points,
or a recorded statement that none exists in a stated setting.

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing. The statements below that say something cannot be obtained are each
relative to a stated comparison class; none is a statement about every construction the
host allows, and none says what the host can or cannot prove.

Prior work this module leans on and does not restate: `Setting`, reading `A`, `Irrefl` of
NineReadings (DER-103); `PtdRel`, `Hom`, `loop`, `hom_ext` of PointedInitiality (DER-102);
`edge`, `edge_holds`, `edge_irrefl_iff`, `qRel` of PointingFloor (DER-331); `BoolComp` of
LocatedCellPrices; `WLEM` of ApartnessSchemaPrices (DER-90). Related and not restated:
`instance_without_law_allows_singleton` of PrimitiveAdmissionFloor (DER-45) and
`not_forced_of_model` of Beginning (DER-333).

Content.
* One supply, five forms. For a pair `a`, `b` of one carrier the following are one
  proposition: `a ≠ b`; some predicate holds of `a` and not of `b`; some irreflexive
  relation relates `a` to `b`; some map into some type sends them to distinct values; some
  injective map from the host `Bool` sends `false` to `a` and `true` to `b`
  (`ne_iff_pred_separates`, `ne_iff_irrefl_related`, `ne_iff_readout`,
  `ne_iff_bool_embeds`). So a carrier has an irreflexive relation with a related pair
  exactly when the host `Bool` embeds in it (`floor_supply_iff_bool_embeds`). None of the
  five is a weaker supply than another.
* Comparison class 1, maps. Inequality is reflected by every map and created by none: a map
  out of a carrier with at most one point takes at most one value, and a carrier onto which
  such a carrier maps has at most one point (`ne_reflected`, `atMostOne_image`,
  `atMostOne_of_onto`, `two_of_onto`).
* Comparison class 2, properties kept by the morphisms of DER-102. Every pointed witnessed
  relation has exactly one morphism to the one-point reflexive object, which is onto
  (`loop_terminal`, `one_point_quotient`). Hence a property of pointed witnessed relations
  that is kept along morphisms and holds of some object holds of the one-point object
  (`forward_property_holds_of_loop`), and no such property implies that the two designated
  points differ (`two_not_from_forward_property`). Inequality of the designated points is
  reflected along morphisms (`two_reflected_by_hom`).
* Comparison class 3, type formers. Carriers built from a supplied sort with at most one
  point by `Unit`, `Empty`, product and function space have at most one point
  (`interp_atMostOne`), so no irreflexive relation on such a carrier relates anything
  (`no_floor_on_code`); the same closure holds for subtypes, quotients, dependent pairs and
  dependent functions (`atMostOne_subtype`, `atMostOne_quot`, `atMostOne_sigma`,
  `atMostOne_pi`). The closure stops at three places of the host, each of which has two
  distinct points outright: a sum (`sum_two`), the sort of propositions (`prop_two`), and
  an inductive type with two constructors (`bool_two`, `option_two`); and `Unit ≠ Empty`
  one level up (`unit_ne_empty`).
* A supply swap, not a derivation. Reading A holds on the carrier `Prop` with the relation
  "not `P`, and `Q`" pointed at `False`, `True` (`propSetting_a`); the inequality used is
  `False ≠ True` of the host's propositions and no inductive two-point type occurs.
  Unshared ends over an arbitrary label sort are irreflexive exactly when the two labels
  differ (`label_ends_irrefl_iff`), so that construction needs a label sort with two
  distinct points (`label_ends_need_two`).
* Reading the two points into the host `Bool`. A Boolean map separating every pair of
  distinct points of every carrier gives the weak law (`boolSeparation_wlem`) and follows
  from Boolean comprehension (`boolSeparation_of_boolComp`); with decidable equality on one
  carrier nothing is paid there (`bool_separates_of_decidableEq`).

Supplied, not derived: the host (Lean core). `funext`, hence `Quot.sound`, is used for the
function-space cases.

Not claimed. Two distinct points are not derived from less. It is not shown that every
construction of the host outside the three comparison classes fails; the three places where
the closure stops are host facts, and the module does not say there are no others. No
minimum or lower bound is claimed. That something occurred is not stated.
-/

namespace WitnessedDifference.TwonessSupply

open WitnessedDifference.ApartnessSchemaPrices (WLEM)
open WitnessedDifference.NineReadings
open WitnessedDifference.PointedInitiality (PtdRel Hom loop hom_ext)
open WitnessedDifference.PointingFloor (edge edge_holds edge_irrefl_iff qRel)
open WitnessedDifference.LocatedCellPrices (BoolComp)

/-- The carrier has two distinct points. -/
def Two (X : Type) : Prop := ∃ a b : X, a ≠ b

/-- The carrier has at most one point. -/
def AtMostOne (X : Type) : Prop := ∀ a b : X, a = b

theorem not_two_of_atMostOne {X : Type} (h : AtMostOne X) : ¬ Two X :=
  fun ⟨a, b, hne⟩ => hne (h a b)

/-! ## One supply, five forms -/

theorem ne_iff_pred_separates {X : Type} (a b : X) :
    a ≠ b ↔ ∃ p : X → Prop, p a ∧ ¬ p b := by
  constructor
  · intro h
    exact ⟨fun x => x = a, rfl, fun e => h e.symm⟩
  · intro ⟨p, ha, hb⟩ e
    subst e
    exact hb ha

theorem ne_iff_irrefl_related {X : Type} (a b : X) :
    a ≠ b ↔ ∃ r : X → X → Prop, Irrefl r ∧ r a b := by
  constructor
  · intro h
    exact ⟨edge a b, (edge_irrefl_iff a b).mpr h, edge_holds a b⟩
  · intro ⟨r, hi, hab⟩ e
    subst e
    exact hi _ hab

theorem ne_iff_readout {X : Type} (a b : X) :
    a ≠ b ↔ ∃ (V : Type) (f : X → V), f a ≠ f b :=
  ⟨fun h => ⟨X, fun x => x, h⟩, fun ⟨_, f, hf⟩ e => hf (congrArg f e)⟩

theorem ne_iff_bool_embeds {X : Type} (a b : X) :
    a ≠ b ↔ ∃ e : Bool → X, e false = a ∧ e true = b ∧ ∀ u v, e u = e v → u = v := by
  constructor
  · intro h
    refine ⟨fun u => cond u b a, rfl, rfl, fun u v huv => ?_⟩
    cases u <;> cases v
    · rfl
    · exact absurd huv h
    · exact absurd huv.symm h
    · rfl
  · intro ⟨e, ha, hb, hinj⟩ hab
    exact Bool.noConfusion (hinj false true ((ha.trans hab).trans hb.symm))

/-- **The floor supply on a carrier is an embedded copy of the host `Bool`.** -/
theorem floor_supply_iff_bool_embeds (X : Type) :
    (∃ r : X → X → Prop, Irrefl r ∧ ∃ a b, r a b) ↔
      ∃ e : Bool → X, ∀ u v, e u = e v → u = v := by
  constructor
  · intro ⟨r, hi, a, b, hab⟩
    obtain ⟨e, _, _, hinj⟩ := (ne_iff_bool_embeds a b).mp
      ((ne_iff_irrefl_related a b).mpr ⟨r, hi, hab⟩)
    exact ⟨e, hinj⟩
  · intro ⟨e, hinj⟩
    have hne : e false ≠ e true := fun h => Bool.noConfusion (hinj _ _ h)
    exact ⟨edge (e false) (e true), (edge_irrefl_iff _ _).mpr hne, _, _, edge_holds _ _⟩

theorem two_iff_bool_embeds (X : Type) :
    Two X ↔ ∃ e : Bool → X, ∀ u v, e u = e v → u = v := by
  constructor
  · intro ⟨a, b, h⟩
    obtain ⟨e, _, _, hinj⟩ := (ne_iff_bool_embeds a b).mp h
    exact ⟨e, hinj⟩
  · intro ⟨e, hinj⟩
    exact ⟨e false, e true, fun h => Bool.noConfusion (hinj _ _ h)⟩

/-! ## Comparison class 1: maps -/

theorem ne_reflected {X Y : Type} (f : X → Y) (a b : X) : f a ≠ f b → a ≠ b :=
  fun h e => h (congrArg f e)

theorem atMostOne_image {X Y : Type} (h : AtMostOne X) (f : X → Y) (x x' : X) :
    f x = f x' := congrArg f (h x x')

theorem atMostOne_of_onto {X Y : Type} (h : AtMostOne X) (f : X → Y)
    (hf : ∀ y, ∃ x, f x = y) : AtMostOne Y := by
  intro y y'
  obtain ⟨x, hx⟩ := hf y
  obtain ⟨x', hx'⟩ := hf y'
  rw [← hx, ← hx']
  exact congrArg f (h x x')

theorem two_of_onto {X Y : Type} (f : X → Y) (hf : ∀ y, ∃ x, f x = y) : Two Y → Two X := by
  intro ⟨y, y', hne⟩
  obtain ⟨x, hx⟩ := hf y
  obtain ⟨x', hx'⟩ := hf y'
  exact ⟨x, x', fun e => hne (by rw [← hx, ← hx', e])⟩

theorem no_irrefl_related_of_atMostOne {X : Type} (h : AtMostOne X) (r : X → X → Prop)
    (hi : Irrefl r) (a b : X) : ¬ r a b := by
  intro hab
  have e := h a b
  subst e
  exact hi _ hab

/-! ## Comparison class 2: properties kept by the morphisms of DER-102 -/

/-- The morphism to the one-point reflexive object. -/
def collapse (S : PtdRel) : Hom S loop := ⟨fun _ => (), rfl, rfl, fun _ _ _ => trivial⟩

/-- The one-point reflexive object receives exactly one morphism from every object. -/
theorem loop_terminal (S : PtdRel) : ∃ h : Hom S loop, ∀ h' : Hom S loop, h' = h :=
  ⟨collapse S, fun _ => hom_ext (funext fun _ => rfl)⟩

/-- **Every pointed witnessed relation has a one-point quotient that is again a pointed
witnessed relation.** -/
theorem one_point_quotient (S : PtdRel) :
    ∃ h : Hom S loop, (∀ y : loop.X, ∃ x, h.f x = y) ∧ AtMostOne loop.X ∧ loop.a = loop.b :=
  ⟨collapse S, fun _ => ⟨S.a, rfl⟩, fun _ _ => rfl, rfl⟩

theorem two_reflected_by_hom {S T : PtdRel} (h : Hom S T) : T.a ≠ T.b → S.a ≠ S.b := by
  intro hne e
  exact hne (by rw [← h.ha, ← h.hb, e])

/-- A property kept along morphisms that holds of some object holds of the one-point
object. -/
theorem forward_property_holds_of_loop (Φ : PtdRel → Prop)
    (hΦ : ∀ S T : PtdRel, Nonempty (Hom S T) → Φ S → Φ T) (S : PtdRel) (h : Φ S) : Φ loop :=
  hΦ S loop ⟨collapse S⟩ h

/-- **No property kept along the morphisms of DER-102, and holding of some object, implies
that the two designated points differ.** -/
theorem two_not_from_forward_property :
    ¬ ∃ Φ : PtdRel → Prop, (∀ S T : PtdRel, Nonempty (Hom S T) → Φ S → Φ T) ∧
      (∃ S, Φ S) ∧ ∀ S, Φ S → S.a ≠ S.b := by
  intro ⟨Φ, hΦ, ⟨S, hS⟩, htwo⟩
  exact htwo loop (forward_property_holds_of_loop Φ hΦ S hS) rfl

/-! ## Comparison class 3: type formers -/

/-- Codes for carriers built from one supplied sort. -/
inductive Code where
  | atom
  | unit
  | empty
  | prod (c d : Code)
  | arrow (c d : Code)

/-- The carrier named by a code over the supplied sort `X`. -/
def Code.interp (X : Type) : Code → Type
  | .atom => X
  | .unit => Unit
  | .empty => Empty
  | .prod c d => c.interp X × d.interp X
  | .arrow c d => c.interp X → d.interp X

/-- **Over a supplied sort with at most one point, every coded carrier has at most one
point.** -/
theorem interp_atMostOne (X : Type) (h : AtMostOne X) : ∀ c : Code, AtMostOne (c.interp X)
  | .atom => h
  | .unit => fun _ _ => rfl
  | .empty => fun a _ => a.elim
  | .prod c d => fun p q => by
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      have e1 : p1 = q1 := interp_atMostOne X h c p1 q1
      have e2 : p2 = q2 := interp_atMostOne X h d p2 q2
      rw [e1, e2]
  | .arrow _ d => fun f g => funext fun x => interp_atMostOne X h d (f x) (g x)

/-- No irreflexive relation on a coded carrier over such a sort relates anything. -/
theorem no_floor_on_code (X : Type) (h : AtMostOne X) (c : Code)
    (r : c.interp X → c.interp X → Prop) (hi : Irrefl r) (a b : c.interp X) : ¬ r a b :=
  no_irrefl_related_of_atMostOne (interp_atMostOne X h c) r hi a b

theorem atMostOne_subtype {X : Type} (h : AtMostOne X) (p : X → Prop) :
    AtMostOne { x : X // p x } :=
  fun a b => Subtype.ext (h a.1 b.1)

theorem atMostOne_quot {X : Type} (h : AtMostOne X) (r : X → X → Prop) : AtMostOne (Quot r) :=
  fun p q => Quot.inductionOn p fun a => Quot.inductionOn q fun b => congrArg (Quot.mk r) (h a b)

theorem atMostOne_sigma {X : Type} (h : AtMostOne X) (B : X → Type)
    (hB : ∀ x, AtMostOne (B x)) : AtMostOne (Σ x, B x) := by
  intro p q
  obtain ⟨a, u⟩ := p
  obtain ⟨a', u'⟩ := q
  have e := h a a'
  subst e
  rw [hB a u u']

theorem atMostOne_pi (X : Type) (B : X → Type) (hB : ∀ x, AtMostOne (B x)) :
    AtMostOne (∀ x, B x) :=
  fun f g => funext fun x => hB x (f x) (g x)

/-- A sum of two one-point carriers has two distinct points. -/
theorem sum_two : Two (Unit ⊕ Unit) := ⟨.inl (), .inr (), fun e => nomatch e⟩

theorem option_two : Two (Option Unit) := ⟨none, some (), fun e => nomatch e⟩

theorem bool_two : Two Bool := ⟨false, true, fun e => Bool.noConfusion e⟩

/-- The sort of propositions has two distinct points. -/
theorem prop_two : Two Prop := ⟨False, True, fun e => Eq.mpr e True.intro⟩

theorem unit_ne_empty : Unit ≠ Empty := fun e => (cast e ()).elim

/-! ## A supply swap -/

/-- Carrier `Prop`, relation "not `P`, and `Q`", pointed at `False`, `True`. -/
def propSetting : Setting where
  X := Prop
  r := fun P Q => ¬ P ∧ Q
  a := False
  b := True
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Reading A on the propositions, with no inductive two-point type. -/
theorem propSetting_a : A propSetting := ⟨⟨fun h => h, True.intro⟩, fun _ h => h.1 h.2⟩

/-- Unshared ends over a label sort `E`: irreflexive exactly when the two labels differ,
provided there is an occurrence. -/
theorem label_ends_irrefl_iff {Oc E : Type} (e0 e1 : E) :
    Irrefl (qRel (fun o : Oc => (o, e0)) (fun o : Oc => (o, e1))) ↔ (Nonempty Oc → e0 ≠ e1) := by
  constructor
  · intro hi ⟨o⟩ e
    exact hi (o, e0) ⟨o, rfl, by rw [e]⟩
  · intro h x ⟨o, h1, h2⟩
    exact h ⟨o⟩ (congrArg Prod.snd (h1.trans h2.symm))

theorem label_ends_need_two {Oc E : Type} (o : Oc) (e0 e1 : E)
    (hi : Irrefl (qRel (fun o : Oc => (o, e0)) (fun o : Oc => (o, e1)))) : Two E :=
  ⟨e0, e1, (label_ends_irrefl_iff e0 e1).mp hi ⟨o⟩⟩

/-! ## Reading the two points into the host `Bool` -/

/-- Every pair of distinct points of every carrier is separated by a Boolean map. -/
def BoolSeparation : Prop := ∀ (X : Type) (a b : X), a ≠ b → ∃ f : X → Bool, f a ≠ f b

theorem boolSeparation_wlem : BoolSeparation → WLEM := by
  intro hs P
  obtain ⟨f, hf⟩ := hs Prop True False (fun e => Eq.mp e True.intro)
  cases Decidable.em (f P = f True) with
  | inl h =>
    exact Or.inr fun hn =>
      hf (h.symm.trans (congrArg f (propext ⟨fun hp => hn hp, False.elim⟩)))
  | inr h =>
    exact Or.inl fun hp => h (congrArg f (propext ⟨fun _ => True.intro, fun _ => hp⟩))

theorem boolSeparation_of_boolComp : BoolComp → BoolSeparation := by
  intro hc X a b hne
  obtain ⟨f, hf⟩ := hc X (fun x => x = a)
  exact ⟨f, fun e => hne ((hf b).mpr (e.symm.trans ((hf a).mp rfl))).symm⟩

theorem bool_separates_of_decidableEq {X : Type} [DecidableEq X] (a b : X) (hne : a ≠ b) :
    ∃ f : X → Bool, f a ≠ f b := by
  refine ⟨fun x => decide (x = a), fun e => ?_⟩
  have h1 : decide (a = a) = true := decide_eq_true rfl
  have h2 : decide (b = a) = true := e.symm.trans h1
  exact hne (of_decide_eq_true h2).symm

end WitnessedDifference.TwonessSupply
