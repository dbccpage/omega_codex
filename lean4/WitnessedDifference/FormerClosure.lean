import WitnessedDifference.TwonessSupply

/-!
# FormerClosure: the declared former grammar of DER-401, enlarged (DER-12100)

New statements, core only. Milestone 1 (the left side), sub-derivation 2 of
`dag/derivations/08_spine/milestones/top_ten_milestones.md`.

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

DER-401 (`TwonessSupply`) has a deep `Code` with `atom`, `unit`, `empty`, `prod`, `arrow`
and proves `interp_atMostOne`, with separate one-step lemmas for subtype, quotient, Σ and Π.
Those one-step lemmas do not compose into a grammar: a Σ whose fibres are themselves
quotients of arrows is not covered by any single statement there. This module states one
grammar that composes all of them and proves closure for it in one induction.

The grammar `Formed X` is an inductive predicate on carriers, built from a supplied sort `X`:

* `atom`, `unit`, `empty` as in DER-401;
* `proof P`: the proofs of one proposition `P`, as the carrier `PLift P` (Prop used inside
  one proposition, not Prop as a carrier of propositions);
* `prod`, and `arrow` with an arbitrary domain;
* `subtype` and `quot` of a formed carrier, with an arbitrary predicate or relation;
* `sigma` with a formed index and formed fibres (both conditions explicit);
* `pi` with an arbitrary domain and formed fibres;
* `wtype`: well-founded trees `W A B` with a formed shape sort and arbitrary arities; this is
  the one recursive single-constructor inductive in the grammar;
* `onto`: the target of an onto map from a formed carrier.

Content.
* `formed_atMostOne`: over a supplied sort with at most one point, every formed carrier has
  at most one point. `formed_no_floor`: so no irreflexive relation on it relates anything.
* `code_formed`: every carrier named by DER-401's `Code` is formed, so this grammar extends
  that comparison class.
* The grammar stays below the three boundaries DER-401 names: `bool_not_formed`,
  `prop_not_formed`, `sum_not_formed`, `option_not_formed`. These are consequences of
  closure, not separate exclusions written into the grammar.
* The side conditions are needed. Without a formed index, Σ produces two points
  (`sigma_index_needed`); without formed fibres, Π does (`pi_fibres_needed`); a W type whose
  shape sort is not formed can have two points (`wtype_shape_needed`). These are fixtures,
  not a proof that no weaker condition works.
* Prop's two roles kept apart: every `PLift P` is formed (`proof_formed`) while `Prop` itself
  has two points (`prop_two` of DER-401) and is not formed.

Supplied, not derived: the host (Lean core) with its `Eq`, `Prop`, function types, `Quot`
and inductive types; `funext` (hence `Quot.sound`) in the arrow, Π and W cases.

Not claimed. A host-wide statement (OWE-201) is not proved: `Formed` is one declared
comparison class. Sum, `Prop` as a carrier and inductive types with two or more
constructors stay outside it, as boundaries. No minimality of the side conditions is
claimed beyond the three fixtures. No parametricity argument is given.
-/

namespace WitnessedDifference.FormerClosure

open WitnessedDifference.NineReadings (Irrefl)
open WitnessedDifference.TwonessSupply
  (AtMostOne Two Code atMostOne_of_onto atMostOne_quot no_irrefl_related_of_atMostOne
   bool_two prop_two sum_two option_two)

/-- Well-founded trees: one constructor, shapes `A`, arities `B a`. -/
inductive W (A : Type) (B : A → Type) : Type where
  | sup (a : A) (f : B a → W A B) : W A B

/-- **The declared former grammar over a supplied sort `X`.** -/
inductive Formed (X : Type) : Type → Prop where
  | atom : Formed X X
  | unit : Formed X Unit
  | empty : Formed X Empty
  | proof (P : Prop) : Formed X (PLift P)
  | prod {A B : Type} : Formed X A → Formed X B → Formed X (A × B)
  | arrow (A : Type) {B : Type} : Formed X B → Formed X (A → B)
  | subtype {A : Type} (p : A → Prop) : Formed X A → Formed X { a : A // p a }
  | quot {A : Type} (r : A → A → Prop) : Formed X A → Formed X (Quot r)
  | sigma {A : Type} (B : A → Type) : Formed X A → (∀ a, Formed X (B a)) →
      Formed X (Σ a, B a)
  | pi (A : Type) (B : A → Type) : (∀ a, Formed X (B a)) → Formed X (∀ a, B a)
  | wtype {A : Type} (B : A → Type) : Formed X A → Formed X (W A B)
  | onto {A B : Type} (f : A → B) : (∀ b, ∃ a, f a = b) → Formed X A → Formed X B

/-- Proofs of one proposition: at most one point. -/
theorem atMostOne_plift (P : Prop) : AtMostOne (PLift P) :=
  fun ⟨_⟩ ⟨_⟩ => rfl

/-- Well-founded trees over a shape sort with at most one point: at most one tree. -/
theorem atMostOne_w {A : Type} (B : A → Type) (hA : AtMostOne A) : AtMostOne (W A B) := by
  intro s
  induction s with
  | sup a f ih =>
    intro t
    cases t with
    | sup a' g =>
      have e := hA a a'
      subst e
      have hfg : f = g := funext fun x => ih x (g x)
      rw [hfg]

/-- **Over a supplied sort with at most one point, every formed carrier has at most one
point.** -/
theorem formed_atMostOne {X : Type} (h : AtMostOne X) {A : Type} (hf : Formed X A) :
    AtMostOne A := by
  induction hf with
  | atom => exact h
  | unit => exact fun _ _ => rfl
  | empty => exact fun a _ => a.elim
  | proof P => exact atMostOne_plift P
  | prod _ _ ihA ihB =>
    intro p q
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    rw [ihA p1 q1, ihB p2 q2]
  | arrow _ _ ihB => exact fun f g => funext fun x => ihB (f x) (g x)
  | subtype p _ ihA => exact fun a b => Subtype.ext (ihA a.1 b.1)
  | quot r _ ihA => exact atMostOne_quot ihA r
  | sigma B _ _ ihA ihB =>
    intro p q
    obtain ⟨a, u⟩ := p
    obtain ⟨a', u'⟩ := q
    have e := ihA a a'
    subst e
    rw [ihB a u u']
  | pi _ B _ ihB => exact fun f g => funext fun x => ihB x (f x) (g x)
  | wtype B _ ihA => exact atMostOne_w B ihA
  | onto f hon _ ihA => exact atMostOne_of_onto ihA f hon

/-- No irreflexive relation on a formed carrier over such a sort relates anything. -/
theorem formed_no_floor {X : Type} (h : AtMostOne X) {A : Type} (hf : Formed X A)
    (r : A → A → Prop) (hi : Irrefl r) (a b : A) : ¬ r a b :=
  no_irrefl_related_of_atMostOne (formed_atMostOne h hf) r hi a b

/-- A formed carrier over such a sort never has two distinct points. -/
theorem formed_not_two {X : Type} (h : AtMostOne X) {A : Type} (hf : Formed X A) :
    ¬ Two A :=
  fun ⟨a, b, hne⟩ => hne (formed_atMostOne h hf a b)

/-- **DER-401's grammar is a part of this one.** -/
theorem code_formed (X : Type) : ∀ c : Code, Formed X (c.interp X)
  | .atom => .atom
  | .unit => .unit
  | .empty => .empty
  | .prod c d => .prod (code_formed X c) (code_formed X d)
  | .arrow _ d => .arrow _ (code_formed X d)

/-- `interp_atMostOne` of DER-401, recovered from the enlarged closure. -/
theorem interp_atMostOne_again (X : Type) (h : AtMostOne X) (c : Code) :
    AtMostOne (c.interp X) :=
  formed_atMostOne h (code_formed X c)

/-! ## The three boundaries stay outside -/

theorem bool_not_formed {X : Type} (h : AtMostOne X) : ¬ Formed X Bool :=
  fun hf => formed_not_two h hf bool_two

theorem prop_not_formed {X : Type} (h : AtMostOne X) : ¬ Formed X Prop :=
  fun hf => formed_not_two h hf prop_two

theorem sum_not_formed {X : Type} (h : AtMostOne X) : ¬ Formed X (Unit ⊕ Unit) :=
  fun hf => formed_not_two h hf sum_two

theorem option_not_formed {X : Type} (h : AtMostOne X) : ¬ Formed X (Option Unit) :=
  fun hf => formed_not_two h hf option_two

/-! ## Prop's two roles -/

/-- Proofs of any one proposition are formed. -/
theorem proof_formed (X : Type) (P : Prop) : Formed X (PLift P) := .proof P

/-- **Prop's two roles.** Over a sort with at most one point, the proofs of every
proposition are formed, and the sort of propositions is not. -/
theorem prop_roles_apart {X : Type} (h : AtMostOne X) :
    (∀ P : Prop, Formed X (PLift P)) ∧ ¬ Formed X Prop :=
  ⟨proof_formed X, prop_not_formed h⟩

/-! ## The side conditions are needed (fixtures) -/

/-- A Σ over the index `Bool` with one-point fibres has two points. -/
theorem sigma_index_needed : Two (Σ _ : Bool, Unit) :=
  ⟨⟨false, ()⟩, ⟨true, ()⟩, fun e => Bool.noConfusion (congrArg Sigma.fst e)⟩

/-- A Π over a one-point domain with fibre `Bool` has two points. -/
theorem pi_fibres_needed : Two (∀ _ : Unit, Bool) :=
  ⟨fun _ => false, fun _ => true, fun e => Bool.noConfusion (congrFun e ())⟩

/-- Shapes of a W type that differ give trees that differ. -/
theorem w_shape_reflected {A : Type} {B : A → Type} (a a' : A) (f : B a → W A B)
    (g : B a' → W A B) (e : W.sup a f = W.sup a' g) : a = a' := by
  cases e
  rfl

/-- A W type with shape sort `Bool` and empty arities has two points. -/
theorem wtype_shape_needed : Two (W Bool fun _ => Empty) :=
  ⟨W.sup false Empty.elim, W.sup true Empty.elim,
    fun e => Bool.noConfusion (w_shape_reflected false true _ _ e)⟩

/-- With the side conditions met, the same shapes give at most one point: the fixtures above
differ from formed carriers only in the condition they drop. -/
theorem fixtures_formed_when_conditions_hold {X : Type} :
    Formed X (Σ _ : Unit, Unit) ∧ Formed X (∀ _ : Unit, Unit) ∧
      Formed X (W Unit fun _ => Empty) :=
  ⟨.sigma _ .unit fun _ => .unit, .pi _ _ fun _ => .unit, .wtype _ .unit⟩

/-! ## A composite instance (the one-step lemmas of DER-401 do not cover it in one
statement) -/

/-- A Σ over a quotient of `X → X`, with fibres the proofs of a predicate paired with a W type
over a subtype of `X`. -/
theorem composite_atMostOne {X : Type} (h : AtMostOne X) (r : (X → X) → (X → X) → Prop)
    (P : Quot r → Prop) (q : X → Prop) :
    AtMostOne (Σ z : Quot r, PLift (P z) × W { x : X // q x } fun _ => Bool) :=
  formed_atMostOne h
    (.sigma _ (.quot r (.arrow X .atom))
      fun z => .prod (.proof (P z)) (.wtype _ (.subtype q .atom)))

/-- Over a sort with two points, the atom alone already has two points: the closure needs its
hypothesis on the supplied sort. -/
theorem atom_needs_hypothesis : Formed Bool Bool ∧ Two Bool := ⟨.atom, bool_two⟩

end WitnessedDifference.FormerClosure
