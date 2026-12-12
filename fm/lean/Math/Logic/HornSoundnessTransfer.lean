import Aleph.«0.0.2.1.0.PrimitiveDifference»

/-!
# Horn-clause soundness transfer for primitive difference

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b,
`research/s9_obligations/lean/S9Obligations/AxiomLattice.lean`
(`Clause`, `transfers_iff_has_falsum_clause`, `entails_irrefl_iff_has_falsum_clause`,
`non_falsum_clause_set_admits_selfdiff`, `atom_head_clause_does_not_transfer`,
`pure_one_point_full_implies_two_point_full`,
`pure_transfer_above_point_iff_has_falsum_clause`,
`pure_transfers_above_point_iff_entails_irrefl`,
`reflexive_point_forces_singleton_f3_countermodel_above_point`,
`transfers_above_point_iff`,
`transfers_above_point_of_entails_reflexive_point_forces_singleton`,
`transfers_above_point_imp_entails_reflexive_point_forces_singleton`).

Layer: structural obstruction. The module states which axiom sets written in a
fixed two-variable Horn grammar are sound for primitive difference (every related
pair is non-identical). It is not an operational specification and not a performed
witnessing: no axiom set is run or checked against data, and nothing is said about
any grammar other than the one below.

Import: `PrimitiveDifference` only; its `irrefl_witness_ne` is the only external
lemma used.

Provenance. The statements carrying the six results are the legacy ones, renamed
(for example `Transfers`/`transfers_iff_has_falsum`, `atom_head_does_not_transfer`,
`pure_one_point_full_implies_two_point_full`, `pure_above_point_iff_has_falsum`,
`forcesSingleton_holds_iff_of_decidableEq`, converse
`transfers_above_point_imp_entails_forces_singleton`). The short definitions
(`Atom`, `Head`, `Clause`, `Atom.eval`, `Head.eval`, `Holds`, `Transfers`,
`TransfersAbovePoint`, `EntailsIrrefl`, `full`) follow the legacy text closely.
The proof scripts and lemma layout are written here: the legacy stepping stones
(atom-head on full, non-falsum on `Unit`, falsum-clause, pure non-falsum on full)
are merged into `diagonal_atoms`, `head_true_on_full` and `full_models_of_no_falsum`,
one lemma covering both the `Unit` countermodel and the pure case; `irreflClause`
and `forcesSingleton` are handled by the generalised `xx_clause_holds_iff`; the
legacy `reflexive_point_forces_singleton_*` lemmas are replaced by shorter ones.
Measured against the legacy file after the renames, about 28 to 35 percent of code
lines still match; nearly all of them are the definitions and statements declared
above as legacy, while the proof scripts are rewritten. `irreflClause_holds_iff` of
the legacy file is not carried. The legacy positive conjunct "the clause mentions the
identity atom" is replaced by `¬ ClausePure` (`forces_singleton_not_pure`); the two
are equivalent here, since `ClausePure c` is exactly "head is not the identity atom
and the identity atom is not in the body".
New here: `transfer_fixtures`, `pure_above_point_fixtures`, `forces_singleton_not_pure`
(and its use in `forces_singleton_countermodel`), `bool_converse_fixture`,
`xx_clause_holds_iff`, the `Decidable` instances for `ClausePure` and `Pure` (the
one for `HasFalsumClause` is also in the legacy file), and the explicit
`Subsingleton`/no-identity-head parameter of `full_models_of_no_falsum`.

Admissions, each named where it is used:
* `S0_lean_core_host`: Lean 4 core host.
* Chosen grammar (admission "two-variable Horn grammar"): clauses over one binary
  relation `r` in the variables `x`, `y`, with atoms `r x x`, `r x y`, `r y x`,
  `r y y` and the identity atom `x = y`; a body is a list of atoms read as a
  conjunction; a head is one atom or falsum; a clause set is a list of clauses read
  as a conjunction. Larger grammars (three variables, function symbols, disjunctive
  heads) are not covered.
* Identity atom `x = y` as an optional primitive (admission "identity atom"):
  the `Pure` fragment omits it; the countermodel section needs it.
* Chosen carrier universe: every carrier is a `Type` (universe 0).
* `DecidableEq alpha` on the carrier: used only in
  `forcesSingleton_holds_iff_of_decidableEq`,
  `transfers_above_point_imp_entails_forces_singleton` and its `Bool` instance
  `bool_converse_fixture` (where the instance is found automatically), as an explicit instance
  argument. It is an admission of this construction (a case split on `x = y`
  without a classical principle), not a hypothesis shown to be necessary.
* "Above the point" (admission "TransfersAbovePoint"): the carrier is required to
  contain two distinct points.

Restated against the legacy source:
* Transfer is defined once, over all types, as soundness of every model:
  `Transfers phi` says that on every type, relation and pair, `Holds r phi` and
  `r a b` give `a != b`. `EntailsIrrefl phi` says every model is `Irrefl` in the
  sense of `PrimitiveDifference`. The equivalence of the two is stated
  (`transfers_iff_entails_irrefl`) and is carried by `irrefl_witness_ne`, not by
  unfolding. The substantive characterisation is the one with the syntactic
  property `HasFalsumClause` (`transfers_iff_has_falsum`).
* The legacy name `ClauseSet` is kept as an abbreviation for `List Clause`. The
  legacy dotted predicates become plain functions in this namespace (`Holds`, `Pure`,
  `HasFalsumClause`, `Transfers`, `TransfersAbovePoint`, with clause-level versions
  `ClauseHolds`, `ClausePure`).
* The legacy `atom_head_clause_does_not_transfer` is stated for a single clause;
  the same single-clause form is carried (`atom_head_does_not_transfer`), and a
  fixture shows a clause set mixing an atom-headed clause with a falsum-headed one
  does transfer, so the single-clause hypothesis is needed.
* The legacy transfer-above-point equivalence with the identity-atom clause is
  carried in its full form: one direction on every type, the converse only with
  `DecidableEq` (see the admission above). Without that instance the converse is
  neither carried nor refuted here; it stays OPEN in this core-only setting.

Negative fixtures, decided: a falsum-headed clause set that transfers and sets
without a falsum clause that do not (`transfer_fixtures`); a pure set on each side
of the above-point equivalence (`pure_above_point_fixtures`); the clause
`r x x -> x = y` transfers above the point yet has a reflexive one-point model, so
it neither entails irreflexivity nor transfers on all types, and it is not pure
(`forces_singleton_countermodel`, `forces_singleton_not_pure`), which shows the
`Pure` hypothesis of the equivalence cannot be dropped.

Left out: the finite sweep table of the legacy tool over carriers 1..4, and the
bridge from this grammar to any other axiom language.

No minimum or lower bound is claimed.
-/
set_option autoImplicit false

namespace OmegaCodex.HornSoundnessTransfer

open OmegaCodex.PrimitiveDifference

/-! ## Grammar (admissions: two-variable Horn grammar, identity atom) -/

/-- The five atoms: the four `r`-atoms over `x`, `y`, and the identity atom
`x = y` (admission "identity atom"). -/
inductive Atom where
  | xx | xy | yx | yy | ident
  deriving DecidableEq

/-- A head is an atom or falsum. -/
inductive Head where
  | atom (a : Atom)
  | falsum
  deriving DecidableEq

/-- A Horn clause: a conjunction of atoms implying a head. -/
structure Clause where
  body : List Atom
  head : Head
  deriving DecidableEq

/-- A clause set is a list of clauses, read as their conjunction. -/
abbrev ClauseSet := List Clause

/-- Truth of an atom at the pair `(x, y)` in the relation `r`. -/
def Atom.eval {α : Type} (r : α → α → Prop) (x y : α) : Atom → Prop
  | .xx => r x x
  | .xy => r x y
  | .yx => r y x
  | .yy => r y y
  | .ident => x = y

/-- Truth of a head at `(x, y)`; falsum is `False`. -/
def Head.eval {α : Type} (r : α → α → Prop) (x y : α) : Head → Prop
  | .atom a => a.eval r x y
  | .falsum => False

/-- A clause holds on `r`: wherever the whole body is true, the head is. -/
def ClauseHolds {α : Type} (r : α → α → Prop) (c : Clause) : Prop :=
  ∀ x y, (∀ a ∈ c.body, a.eval r x y) → c.head.eval r x y

/-- A clause set holds on `r`: every member does. -/
def Holds {α : Type} (r : α → α → Prop) (phi : ClauseSet) : Prop :=
  ∀ c ∈ phi, ClauseHolds r c

/-- A clause is pure: no identity atom in its body or head. -/
def ClausePure (c : Clause) : Prop :=
  c.head ≠ .atom .ident ∧ Atom.ident ∉ c.body

/-- A clause set is pure: every member is. -/
def Pure (phi : ClauseSet) : Prop := ∀ c ∈ phi, ClausePure c

/-- Some clause of the set has head falsum. -/
def HasFalsumClause (phi : ClauseSet) : Prop :=
  ∃ c ∈ phi, c.head = .falsum

instance (c : Clause) : Decidable (ClausePure c) := by
  unfold ClausePure
  infer_instance

instance (phi : ClauseSet) : Decidable (Pure phi) := by
  unfold Pure
  infer_instance

instance (phi : ClauseSet) : Decidable (HasFalsumClause phi) := by
  unfold HasFalsumClause
  infer_instance

/-- The relation holding between all pairs. -/
def full (α : Type) : α → α → Prop := fun _ _ => True

/-- Transfer: on every type, every model relates only non-identical points. -/
def Transfers (phi : ClauseSet) : Prop :=
  ∀ (α : Type) (r : α → α → Prop) (a b : α), Holds r phi → r a b → a ≠ b

/-- Transfer above the point: the same on types with two distinct points. -/
def TransfersAbovePoint (phi : ClauseSet) : Prop :=
  ∀ (α : Type) (r : α → α → Prop) (a b : α),
    (∃ u v : α, u ≠ v) → Holds r phi → r a b → a ≠ b

/-- Entailment of irreflexivity: every model, on every type, is `Irrefl`. -/
def EntailsIrrefl (phi : ClauseSet) : Prop :=
  ∀ (α : Type) (r : α → α → Prop), Holds r phi → Irrefl r

/-- The clause `r x x -> falsum`. -/
def irreflClause : Clause := ⟨[.xx], .falsum⟩

/-- The clause `r x x -> x = y`, which mentions the identity atom. -/
def forcesSingleton : Clause := ⟨[.xx], .atom .ident⟩

/-! ## Two lemmas used throughout -/

/-- At a reflexive point of `r`, every atom is true at the diagonal pair. -/
theorem diagonal_atoms {α : Type} {r : α → α → Prop} {x : α} (hx : r x x)
    (a : Atom) : a.eval r x x := by
  cases a <;> first | exact hx | exact rfl

/-- The full relation makes true every head that is neither falsum nor (unless
the carrier has at most one point) the identity atom. -/
theorem head_true_on_full {α : Type} (h : Head) (x y : α) (hf : h ≠ .falsum)
    (hid : h ≠ .atom .ident ∨ Subsingleton α) : h.eval (full α) x y := by
  cases h with
  | falsum => exact absurd rfl hf
  | atom a =>
    cases a with
    | ident =>
      rcases hid with hne | hsub
      · exact absurd rfl hne
      · exact Subsingleton.elim x y
    | xx | xy | yx | yy => exact trivial

/-- A clause set without falsum head holds on the full relation of any carrier
that is a single point or where no identity-atom head occurs. -/
theorem full_models_of_no_falsum (phi : ClauseSet) (α : Type)
    (hf : ¬ HasFalsumClause phi)
    (hid : (∀ c ∈ phi, c.head ≠ .atom .ident) ∨ Subsingleton α) :
    Holds (full α) phi := by
  intro c hc x y _
  apply head_true_on_full c.head x y (fun h => hf ⟨c, hc, h⟩)
  rcases hid with h | h
  · exact Or.inl (h c hc)
  · exact Or.inr h

/-- Clauses whose body is `[r x x]` hold on `r` exactly when every reflexive point
makes the head true at every pair it starts. -/
theorem xx_clause_holds_iff {α : Type} (r : α → α → Prop) (h : Head) :
    ClauseHolds r ⟨[.xx], h⟩ ↔ ∀ x y, r x x → h.eval r x y := by
  constructor
  · intro hc x y hx
    exact hc x y (fun a ha => by
      cases List.mem_singleton.mp ha
      exact hx)
  · intro hc x y hb
    exact hc x y (hb .xx (List.mem_singleton.mpr rfl))

/-! ## Which clause sets transfer, on every type -/

/-- A set with a falsum-headed clause entails irreflexivity. -/
theorem has_falsum_entails_irrefl (phi : ClauseSet) (h : HasFalsumClause phi) :
    EntailsIrrefl phi := by
  obtain ⟨c, hc, hhead⟩ := h
  intro α r hphi x hx
  have := hphi c hc x x (fun a _ => diagonal_atoms hx a)
  rw [hhead] at this
  exact this

/-- Transfer and entailing irreflexivity coincide; the step from `Irrefl` back to
non-identity of related points is `irrefl_witness_ne`. -/
theorem transfers_iff_entails_irrefl (phi : ClauseSet) :
    Transfers phi ↔ EntailsIrrefl phi :=
  ⟨fun h _ r hphi x hx => h _ r x x hphi hx rfl,
   fun h _ r _ _ hphi hab => irrefl_witness_ne (h _ r hphi) hab⟩

/-- On every type, a clause set transfers iff it has a falsum-headed clause. For a
set without one, the full relation on `Unit` is a model with a reflexive point. -/
theorem transfers_iff_has_falsum (phi : ClauseSet) :
    Transfers phi ↔ HasFalsumClause phi := by
  refine ⟨fun h => Decidable.byContradiction fun hf => ?_,
    fun hf => (transfers_iff_entails_irrefl phi).mpr (has_falsum_entails_irrefl phi hf)⟩
  have hm := full_models_of_no_falsum phi Unit hf
    (Or.inr ⟨fun _ _ => rfl⟩)
  exact h Unit (full Unit) () () hm trivial rfl

/-- Entailing irreflexivity is also having a falsum-headed clause. -/
theorem entails_irrefl_iff_has_falsum (phi : ClauseSet) :
    EntailsIrrefl phi ↔ HasFalsumClause phi :=
  (transfers_iff_entails_irrefl phi).symm.trans (transfers_iff_has_falsum phi)

/-- A single clause whose head is an atom, the identity atom included, does not
transfer. -/
theorem atom_head_does_not_transfer (c : Clause) (a : Atom)
    (hh : c.head = .atom a) : ¬ Transfers [c] := by
  intro ht
  obtain ⟨d, hd, hdh⟩ := (transfers_iff_has_falsum [c]).mp ht
  rw [List.mem_singleton.mp hd, hh] at hdh
  exact Head.noConfusion hdh

/-- Decided fixtures. Transfers: falsum clauses, also with the identity atom in the
body, also next to an atom-headed clause. Does not transfer: the empty set, an
atom-headed clause, an identity-headed clause. The mixed set shows the
single-clause hypothesis of `atom_head_does_not_transfer` is needed. -/
theorem transfer_fixtures :
    Transfers [irreflClause] ∧
    Transfers [⟨[.xy, .yx], .falsum⟩] ∧
    Transfers [⟨[.ident], .falsum⟩] ∧
    Transfers [⟨[], .atom .xy⟩, irreflClause] ∧
    ¬ Transfers [] ∧
    ¬ Transfers [⟨[.xy], .atom .yx⟩] ∧
    ¬ Transfers [forcesSingleton] := by
  have pos : ∀ phi : ClauseSet, HasFalsumClause phi → Transfers phi :=
    fun phi h => (transfers_iff_has_falsum phi).mpr h
  have neg : ∀ phi : ClauseSet, ¬ HasFalsumClause phi → ¬ Transfers phi :=
    fun phi h ht => h ((transfers_iff_has_falsum phi).mp ht)
  exact ⟨pos _ (by decide), pos _ (by decide), pos _ (by decide), pos _ (by decide),
    neg _ (by decide), neg _ (by decide), neg _ (by decide)⟩

/-! ## Pure clause sets above the point -/

/-- A pure set that holds on the one-point full relation holds on the full relation
on `Bool`. -/
theorem pure_one_point_full_implies_two_point_full (phi : ClauseSet) (hp : Pure phi)
    (h1 : Holds (full Unit) phi) : Holds (full Bool) phi := by
  refine full_models_of_no_falsum phi Bool ?_ (Or.inl fun c hc => (hp c hc).1)
  rintro ⟨c, hc, hhead⟩
  have := h1 c hc () () (fun a _ => diagonal_atoms (r := full Unit) trivial a)
  rw [hhead] at this
  exact this

/-- For pure sets, transfer above the point is having a falsum-headed clause. A pure
set without one holds on the full relation on `Bool`, which has two distinct points
and a reflexive one. -/
theorem pure_above_point_iff_has_falsum (phi : ClauseSet) (hp : Pure phi) :
    TransfersAbovePoint phi ↔ HasFalsumClause phi := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hf => ?_
    have hm := full_models_of_no_falsum phi Bool hf (Or.inl fun c hc => (hp c hc).1)
    exact h Bool (full Bool) true true ⟨true, false, Bool.noConfusion⟩ hm trivial rfl
  · intro hf _ r _ _ _ hphi hab
    exact irrefl_witness_ne (has_falsum_entails_irrefl phi hf _ r hphi) hab

/-- For pure sets, transfer above the point is entailing irreflexivity. -/
theorem pure_above_point_iff_entails_irrefl (phi : ClauseSet) (hp : Pure phi) :
    TransfersAbovePoint phi ↔ EntailsIrrefl phi :=
  (pure_above_point_iff_has_falsum phi hp).trans
    (entails_irrefl_iff_has_falsum phi).symm

/-- Decided fixtures for both sides of the pure equivalence: a pure set with a
falsum clause is on the transferring side, and a pure atom-headed set and the empty
set are on the other. -/
theorem pure_above_point_fixtures :
    (Pure [irreflClause] ∧ TransfersAbovePoint [irreflClause] ∧
      EntailsIrrefl [irreflClause]) ∧
    (Pure [⟨[.xy], .atom .yx⟩] ∧ ¬ TransfersAbovePoint [⟨[.xy], .atom .yx⟩] ∧
      ¬ EntailsIrrefl [⟨[.xy], .atom .yx⟩]) ∧
    (Pure ([] : ClauseSet) ∧ ¬ TransfersAbovePoint ([] : ClauseSet) ∧
      ¬ EntailsIrrefl ([] : ClauseSet)) := by
  have pos : ∀ phi : ClauseSet, Pure phi → HasFalsumClause phi →
      TransfersAbovePoint phi ∧ EntailsIrrefl phi :=
    fun phi hp hf => ⟨(pure_above_point_iff_has_falsum phi hp).mpr hf,
      (entails_irrefl_iff_has_falsum phi).mpr hf⟩
  have neg : ∀ phi : ClauseSet, Pure phi → ¬ HasFalsumClause phi →
      ¬ TransfersAbovePoint phi ∧ ¬ EntailsIrrefl phi :=
    fun phi hp hf => ⟨fun h => hf ((pure_above_point_iff_has_falsum phi hp).mp h),
      fun h => hf ((entails_irrefl_iff_has_falsum phi).mp h)⟩
  exact ⟨⟨by decide, pos _ (by decide) (by decide)⟩,
    ⟨by decide, neg _ (by decide) (by decide)⟩,
    ⟨by decide, neg _ (by decide) (by decide)⟩⟩

/-! ## The identity-atom countermodel and the extent above the point -/

/-- `r x x -> x = y` holds on `r` iff every reflexive point equals every point. -/
theorem forcesSingleton_holds_iff {α : Type} (r : α → α → Prop) :
    ClauseHolds r forcesSingleton ↔ ∀ x y, r x x → x = y :=
  xx_clause_holds_iff r (.atom .ident)

/-- A reflexive point equal to every point leaves no reflexive point on a carrier
with two distinct points. -/
theorem forces_singleton_irrefl_of_two_points {α : Type}
    (r : α → α → Prop) (h : ∀ x y, r x x → x = y) (huv : ∃ u v : α, u ≠ v) :
    Irrefl r := by
  obtain ⟨u, v, hne⟩ := huv
  exact fun x hx => hne ((h x u hx).symm.trans (h x v hx))

/-- A set all of whose models satisfy `r x x -> x = y` transfers above the point. -/
theorem transfers_above_point_of_entails_forces_singleton (phi : ClauseSet)
    (h : ∀ (α : Type) (r : α → α → Prop), Holds r phi → ClauseHolds r forcesSingleton) :
    TransfersAbovePoint phi := fun α r _ _ huv hphi hab =>
  irrefl_witness_ne (forces_singleton_irrefl_of_two_points r
    ((forcesSingleton_holds_iff r).mp (h α r hphi)) huv) hab

/-- `r x x -> x = y` itself transfers above the point. -/
theorem forces_singleton_transfers_above_point :
    TransfersAbovePoint [forcesSingleton] :=
  transfers_above_point_of_entails_forces_singleton _
    fun _ _ hphi => hphi _ (List.mem_singleton.mpr rfl)

/-- `r x x -> x = y` is satisfied by the one-point full relation, which is
reflexive, so the clause does not entail irreflexivity. -/
theorem forces_singleton_not_entails_irrefl : ¬ EntailsIrrefl [forcesSingleton] := by
  intro h
  have hm : Holds (full Unit) [forcesSingleton] := by
    intro c hc
    rw [List.mem_singleton.mp hc, forcesSingleton_holds_iff]
    exact fun _ _ _ => rfl
  exact h Unit (full Unit) hm () trivial

/-- The identity atom occurs in `r x x -> x = y`, so the clause is not pure. -/
theorem forces_singleton_not_pure : ¬ ClausePure forcesSingleton :=
  fun h => h.1 rfl

/-- Countermodel: `r x x -> x = y` transfers above the point yet neither entails
irreflexivity nor transfers on all types; it is not pure, so the `Pure` hypothesis
of the pure equivalence cannot be dropped. -/
theorem forces_singleton_countermodel :
    ¬ ClausePure forcesSingleton ∧
    TransfersAbovePoint [forcesSingleton] ∧
    ¬ EntailsIrrefl [forcesSingleton] ∧
    ¬ Transfers [forcesSingleton] :=
  ⟨forces_singleton_not_pure, forces_singleton_transfers_above_point,
   forces_singleton_not_entails_irrefl,
   fun h => forces_singleton_not_entails_irrefl ((transfers_iff_entails_irrefl _).mp h)⟩

/-! ## Decidable equality enters here (admission: `DecidableEq alpha`) -/

/-- With `DecidableEq` on the carrier (explicit instance argument, admission), the
clause `r x x -> x = y` holds on `r` iff `r` is irreflexive whenever two points
differ. The instance is used only to split on `x = y`. -/
theorem forcesSingleton_holds_iff_of_decidableEq {α : Type}
    [DecidableEq α] (r : α → α → Prop) :
    ClauseHolds r forcesSingleton ↔ ((∃ u v : α, u ≠ v) → Irrefl r) := by
  refine (forcesSingleton_holds_iff r).trans ⟨fun h huv => ?_, fun h x y hx => ?_⟩
  · exact forces_singleton_irrefl_of_two_points r h huv
  · cases Decidable.em (x = y) with
    | inl he => exact he
    | inr hne => exact absurd hx (h ⟨x, y, hne⟩ x)

/-- Transfer above the point as an extent: models irreflexive wherever two points
differ. -/
theorem transfers_above_point_iff (phi : ClauseSet) :
    TransfersAbovePoint phi ↔
      ∀ (α : Type) (r : α → α → Prop), Holds r phi → (∃ u v : α, u ≠ v) → Irrefl r :=
  ⟨fun h _ r hphi huv x hx => h _ r x x huv hphi hx rfl,
   fun h _ r _ _ huv hphi hab => irrefl_witness_ne (h _ r hphi huv) hab⟩

/-- Converse of `transfers_above_point_of_entails_forces_singleton`, on carriers
with decidable equality (explicit instance, admission). Without the instance this
direction is not carried here. -/
theorem transfers_above_point_imp_entails_forces_singleton
    (phi : ClauseSet) (h : TransfersAbovePoint phi) (α : Type) [DecidableEq α]
    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton :=
  (forcesSingleton_holds_iff_of_decidableEq r).mpr
    ((transfers_above_point_iff phi).mp h α r hphi)

/-- A concrete instance on `Bool`: every relation satisfying `r x x -> falsum`
satisfies `r x x -> x = y`. -/
theorem bool_converse_fixture (r : Bool → Bool → Prop)
    (h : Holds r [irreflClause]) : ClauseHolds r forcesSingleton :=
  transfers_above_point_imp_entails_forces_singleton [irreflClause]
    ((pure_above_point_iff_has_falsum _ (by decide)).mpr (by decide)) Bool r h

end OmegaCodex.HornSoundnessTransfer
