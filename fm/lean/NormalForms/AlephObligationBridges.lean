import Aleph.«0.4.4.0.125.SnTheorems»
import Aleph.«0.0.2.3.0.PrimDiff»
import Aleph.«1.1.0.0.137.PrimitivePassage»
import Aleph.«0.0.1.0.0.PointedRelations»

/-!
# ANA-057 v0.8.0 slice 3: upstream Aleph bridges and derivation obligations

Scope: obligations 19-33 of the ANA-057 normal-forms ledger
(`obl.aonf.station_order_is_supplied_not_derived` through
`obl.narnf.boxed_law_two`), one theorem group per obligation.

Upstream sources used as bridges (no Aleph type is copied or redefined):
* `PrimDiff.collision_of_identifying_witness`,
  `PrimDiff.collision_not_irrefl`, `PrimDiff.D2_initial_pointed`,
  `PrimDiff.irrefl_witness_ne` in `fm/lean/Aleph/0.0.2.3.0.PrimDiff.lean`.
* `Aleph.PointedRelations.d2_initial` in
  `fm/lean/Aleph/0.0.1.0.0.PointedRelations.lean` (the morphism-class
  initiality recorded in `0.0.2.0.0.PointedInitiality.lean`).
* `Aleph.Apartness.bool_ne_isApart` in `fm/lean/Aleph/0.0.1.2.0.Apartness.lean`
  states that inequality on `Bool` is an apartness. That module is not a
  root of any library in `fm/lean/lakefile.toml` at this head, so it
  cannot be imported into the `NormalForms` library; obligation 20
  records its three properties locally and cites it textually.

Obligations with no matching upstream theorem are proved locally over
explicit finite carriers and are marked "absent upstream, proved locally"
in their section comments.

For `obl.narnf.boxed_law_two`: the contract `nf.epistemic.nar_nf` cites
ref `002_s_n`, section `sn.md`. Rechecked at post-#1730 main `baf182ca`
against the three sources named by Jeremy: `002_s_n` is a folder/strand
name, not a file. `dag/derivations/05_mssn_sn/tfq_0510_sn_two_boxed_laws.md`
(TFQ-0510) records the two boxed laws as design rules, not theorems: no
Lean statement of the boxed laws exists there (recorded as a missing
obligation), no checker enforces them, and the archived SN-C01 label is
superseded and not adopted. `atlas/ANA-000-ALEPH/paper.md` describes
`evaluate_two_boxed_laws_gate` (`src/aleph/src/cochain_obstruction.rs`)
as a metadata checker on supplied flags whose PASS is a candidate check
only, not a licensed lift, and
`atlas/ANA-000-ALEPH/paper_lean_reference_map.yaml` has no boxed-law
theorem entry. The Boxed Law 2 statement itself is recorded in
`atlas/ANA-057-NORMAL-FORMS/docs/normal_forms/sn/README.md`
(lines 55 and 78-79: the representation arrow `S(n) -> R(S(n))` is
strictly one-way; external realizations possess zero authority to extend
Genesis) and in the contract's formal statement. The theorem in that
section is scoped to that recorded statement, and the obligation is
fenced as not bridged to an upstream Lean theorem, because none exists.

Terms: every result holds on the terms stated in its section.
AuthorityEffect: None.
-/

namespace NormalForms.AlephObligationBridges

/-! ## 19. obl.aonf.station_order_is_supplied_not_derived
Absent upstream as a station-order theorem (the AONF contract records the
order as declared upstream in prose), proved locally.
Two orderings of the same two base states, both listing each state once,
whose first station differs; the transition that reads the first station
therefore differs. The state set does not determine the order. -/

/-- A two-state ordering of the base states `false` and `true`:
one of the two lists that contains each state exactly once. -/
def ValidOrder (ord : List Bool) : Prop :=
  ord = [false, true] ∨ ord = [true, false]

/-- The transition read from an ordering: move to its first station. -/
def firstStation : List Bool → Bool
  | x :: _ => x
  | [] => false

theorem station_order_one_valid : ValidOrder [false, true] := Or.inl rfl
theorem station_order_two_valid : ValidOrder [true, false] := Or.inr rfl

theorem station_order_changes_transition :
    firstStation [false, true] ≠ firstStation [true, false] := by decide

/-- The two orderings range over the same base states. -/
theorem station_order_same_states :
    ∀ x : Bool, x ∈ ([false, true] : List Bool) ↔ x ∈ ([true, false] : List Bool) := by
  decide

/-! ## 20. obl.apnf.minimal_countermodel_exhaustion
Upstream: the apartness side is `Aleph.Apartness.bool_ne_isApart`.
The countermodel exhaustion is absent upstream as a Lean theorem
(the APNF contract cites a finite enumeration in Python), proved locally.
Bool-valued relations on `Bool` and on `Fin 3`; each axiom has a
countermodel in which the other two axioms hold, and on a one-element
carrier no irreflexive relation fails symmetry or cotransitivity, so the
countermodels are minimal in carrier size for their axiom. -/

/-- Bool-valued relation properties, stated computationally. -/
def bIrrefl (r : Bool → Bool → Bool) : Bool := !(r false false) && !(r true true)
def bSymm (r : Bool → Bool → Bool) : Bool := (r false true == r true false)
def bCotrans (r : Bool → Bool → Bool) : Bool :=
  decide (∀ x y : Bool, r x y = true → ∀ z : Bool, r x z = true ∨ r z y = true)

/-- Countermodel to irreflexivity only: the total relation. -/
def cmTotal : Bool → Bool → Bool := fun _ _ => true
theorem cm_total_fails_irrefl : bIrrefl cmTotal = false := rfl
theorem cm_total_symm : bSymm cmTotal = true := rfl
theorem cm_total_cotrans : bCotrans cmTotal = true := rfl

/-- Countermodel to symmetry only: the oriented pair. -/
def cmOriented : Bool → Bool → Bool :=
  fun x y => (x == false) && (y == true)
theorem cm_oriented_irrefl : bIrrefl cmOriented = true := rfl
theorem cm_oriented_fails_symm : bSymm cmOriented = false := rfl
theorem cm_oriented_cotrans : bCotrans cmOriented = true := rfl

/-- Countermodel to cotransitivity only, on `Fin 3`: the single
symmetric pair `0 ~ 2`, with `1` unrelated to both. -/
def cmPair02 : Fin 3 → Fin 3 → Bool :=
  fun x y => (x.val == 0 && y.val == 2) || (x.val == 2 && y.val == 0)
theorem cm_pair02_irrefl :
    (∀ x : Fin 3, cmPair02 x x = false) := by
  intro x
  obtain ⟨v, hv⟩ := x
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;> rfl
theorem cm_pair02_symm :
    (∀ x y : Fin 3, cmPair02 x y = cmPair02 y x) := by
  intro x y
  obtain ⟨v, hv⟩ := x
  obtain ⟨w, hw⟩ := y
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have hw3 : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;> rcases hw3 with rfl | rfl | rfl <;> rfl
theorem cm_pair02_fails_cotrans :
    ¬ (∀ x y : Fin 3, cmPair02 x y = true → ∀ z : Fin 3,
        cmPair02 x z = true ∨ cmPair02 z y = true) := by
  intro h
  rcases h 0 2 rfl 1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- Every irreflexive symmetric Bool-valued relation on `Bool` is
cotransitive, establishing that `Fin 3` is genuinely minimal for a
cotransitivity-only countermodel (`cmPair02`). -/
theorem bool_irrefl_symm_implies_cotrans (r : Bool → Bool → Bool)
    (hirr : bIrrefl r = true) (_hsymm : bSymm r = true) :
    bCotrans r = true := by
  unfold bIrrefl at hirr
  unfold bCotrans
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hirr
  refine decide_eq_true ?_
  intro x y hxy z
  cases x <;> cases y <;> cases z
  · rw [hirr.1] at hxy; cases hxy
  · rw [hirr.1] at hxy; cases hxy
  · exact Or.inr hxy
  · exact Or.inl hxy
  · exact Or.inl hxy
  · exact Or.inr hxy
  · rw [hirr.2] at hxy; cases hxy
  · rw [hirr.2] at hxy; cases hxy

/-- Minimality: on a one-element carrier every irreflexive Bool-valued
relation is symmetric and cotransitive, so no smaller countermodel
exists for symmetry or cotransitivity. -/
theorem unit_no_countermodel (r : Unit → Unit → Bool) (h : r () () = false) :
    (∀ x y : Unit, r x y = r y x) ∧
    (∀ x y : Unit, r x y = true → ∀ z : Unit, r x z = true ∨ r z y = true) := by
  refine ⟨fun x y => by cases x; cases y; rfl, ?_⟩
  intro x y hxy z
  cases x; cases y; cases z
  simp [h] at hxy

/-- The apartness side, bridged to upstream: inequality on `Bool` is an
apartness (irreflexive, symmetric, cotransitive). -/
theorem bool_ne_apartness_local :
    (∀ x : Bool, ¬ (x ≠ x)) ∧
    (∀ x y : Bool, x ≠ y → y ≠ x) ∧
    (∀ x y : Bool, x ≠ y → ∀ z : Bool, x ≠ z ∨ z ≠ y) :=
  ⟨fun _ h => h rfl, fun _ _ h => Ne.symm h,
   fun x y hxy z => by
     by_cases hxz : x = z
     · right; intro hzy; exact hxy (hxz.trans hzy)
     · left; exact hxz⟩

/-! ## 21. obl.obnf.identification_always_collides
Upstream bridge: `PrimDiff.collision_of_identifying_witness`
(`fm/lean/Aleph/0.0.2.3.0.PrimDiff.lean`). A non-injective identification
of two distinct elements, one of them witnessed apart from the other,
is a `PrimDiff.CollapseCollision`; the fiber statement is recorded
directly. -/

theorem identification_always_collides {α β : Type} {r : α → α → Prop}
    {a b : α} (h : r a b) {c : α → β} (hc : c a = c b) :
    PrimDiff.CollapseCollision r c :=
  PrimDiff.collision_of_identifying_witness h hc

/-- The collapsed fiber contains two distinct elements: the list
`[a, b]` has no duplicates and every entry maps to the same report. -/
theorem identification_fiber_has_two {α β : Type} (c : α → β) {a b : α}
    (hab : a ≠ b) (hc : c a = c b) :
    [a, b].Nodup ∧ ∀ x ∈ [a, b], c x = c a := by
  refine ⟨by simp [hab], ?_⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · rfl
  · exact hc.symm

/-! ## 22. obl.obnf.collision_becomes_obstruction_under_irreflexivity
Upstream bridge: `PrimDiff.collision_of_identifying_witness` together
with `PrimDiff.collision_not_irrefl`, packaged as a
`PrimDiff.FidelityObstruction` for the protected law "the pushforward
relation is irreflexive". -/

theorem collision_becomes_obstruction_under_irreflexivity
    {α β : Type} {r : α → α → Prop} {a b : α} (h : r a b)
    {c : α → β} (hc : c a = c b) :
    PrimDiff.FidelityObstruction (fun s => PrimDiff.Irrefl s) r c :=
  ⟨PrimDiff.collision_of_identifying_witness h hc,
   PrimDiff.collision_not_irrefl (PrimDiff.collision_of_identifying_witness h hc)⟩

/-! ## 23. obl.pdnf.two_element_realization_classification
Absent upstream in this exact enumerated form (upstream `PrimDiff`
records the `D2`/`S2` realizations), proved locally by `decide` over the
explicit list of all 16 Bool-valued relations, represented as
4-tuples `(r ff, r ft, r tf, r tt)`. -/

/-- A two-element relation as its four matrix entries. -/
abbrev Rel2 := Bool × Bool × Bool × Bool

/-- Read a matrix entry. -/
def relAt (t : Rel2) : Bool → Bool → Bool
  | false, false => t.1
  | false, true => t.2.1
  | true, false => t.2.2.1
  | true, true => t.2.2.2

/-- All 16 matrices. -/
def allRel2 : List Rel2 :=
  [ (false, false, false, false), (false, false, false, true),
    (false, false, true, false), (false, false, true, true),
    (false, true, false, false), (false, true, false, true),
    (false, true, true, false), (false, true, true, true),
    (true, false, false, false), (true, false, false, true),
    (true, false, true, false), (true, false, true, true),
    (true, true, false, false), (true, true, false, true),
    (true, true, true, false), (true, true, true, true) ]

theorem allRel2_length : allRel2.length = 16 := rfl
theorem allRel2_nodup : allRel2.Nodup := by decide

/-- Every Bool-valued relation on `Bool` is one of the 16 matrices. -/
theorem every_bool_rel_is_rel2 (r : Bool → Bool → Bool) :
    (r false false, r false true, r true false, r true true) ∈ allRel2 := by
  cases h1 : r false false <;> cases h2 : r false true <;>
    cases h3 : r true false <;> cases h4 : r true true <;> decide

def irreflB (t : Rel2) : Bool := !t.1 && !t.2.2.2
def symmB (t : Rel2) : Bool := t.2.1 == t.2.2.1
def transB (t : Rel2) : Bool :=
  decide (∀ x y z : Bool, relAt t x y = true → relAt t y z = true →
    relAt t x z = true)
def apartB (t : Rel2) : Bool :=
  irreflB t && symmB t &&
    decide (∀ x y : Bool, relAt t x y = true → ∀ z : Bool,
      relAt t x z = true ∨ relAt t z y = true)

theorem count_irrefl : (allRel2.filter irreflB).length = 4 := by decide
theorem count_symm : (allRel2.filter symmB).length = 8 := by decide
theorem count_trans : (allRel2.filter transB).length = 13 := by decide
theorem count_irrefl_symm :
    (allRel2.filter (fun t => irreflB t && symmB t)).length = 2 := by decide
theorem count_apart : (allRel2.filter apartB).length = 2 := by decide

/-- Exact apartness classification: the empty relation and `≠`. -/
theorem apart_classification (t : Rel2) :
    apartB t = true ↔
      t = (false, false, false, false) ∨ t = (false, true, true, false) := by
  obtain ⟨a, b, c, d⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact irreflexive-and-symmetric classification: the same two. -/
theorem irrefl_symm_classification (t : Rel2) :
    (irreflB t && symmB t) = true ↔
      t = (false, false, false, false) ∨ t = (false, true, true, false) := by
  obtain ⟨a, b, c, d⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 24. obl.pdnf.horn_axiom_lattice_classification
Absent upstream (the PDNF contract records the Horn lattice as
`open_upstream`, section S9), proved locally. The Horn axioms here are
irreflexivity, symmetry, asymmetry, transitivity, cotransitivity over
Bool-valued relations. Recorded: the implication asymmetry → irreflexivity
(on any carrier), and separating countermodels, on `Bool` or `Fin 3`,
for each strict inclusion claimed in the comments. Each countermodel is
checked by `decide`. -/

def asymmB (t : Rel2) : Bool := !(t.2.1 && t.2.2.1) && !t.1 && !t.2.2.2

/-- Asymmetry implies irreflexivity, on any carrier. -/
theorem asymm_implies_irrefl {α : Type} {r : α → α → Prop}
    (h : ∀ x y, r x y → ¬ r y x) : ∀ x, ¬ r x x :=
  fun x hx => h x x hx hx

/-- Asymmetric and transitive does not imply symmetric: `D2`. -/
def d2B : Rel2 := (false, true, false, false)
theorem d2_asymm : asymmB d2B = true := rfl
theorem d2_trans : transB d2B = true := rfl
theorem d2_not_symm : symmB d2B = false := rfl

/-- Irreflexive and symmetric does not imply asymmetric, and
irreflexive, symmetric and cotransitive does not imply transitive in
the other direction either; the separator recorded here for
"irreflexive + symmetric does not imply asymmetric" is `≠` on `Bool`,
which is also cotransitive: -/
def neqB : Rel2 := (false, true, true, false)
theorem neq_irrefl : irreflB neqB = true := rfl
theorem neq_symm : symmB neqB = true := rfl
theorem neq_not_asymm : asymmB neqB = false := rfl
theorem neq_cotrans : apartB neqB = true := rfl
theorem neq_not_trans : transB neqB = false := rfl

/-- Transitive and not cotransitive: on `Fin 3`, the single directed edge
`0 → 1`. -/
def dir01 : Fin 3 → Fin 3 → Bool :=
  fun x y => x.val == 0 && y.val == 1

theorem dir01_trans :
    ∀ x y z : Fin 3, dir01 x y = true → dir01 y z = true → dir01 x z = true := by
  intro x y z hxy hyz
  unfold dir01 at hxy hyz
  simp only [Bool.and_eq_true, beq_iff_eq] at hxy hyz
  exact absurd (hyz.1.symm.trans hxy.2) (by decide)

theorem dir01_not_cotrans :
    ¬ (∀ x y : Fin 3, dir01 x y = true → ∀ z : Fin 3,
        dir01 x z = true ∨ dir01 z y = true) := by
  intro h
  rcases h 0 1 rfl 2 with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- Transitive does not imply irreflexive: equality on `Bool`. -/
def eqB : Rel2 := (true, false, false, true)
theorem eq_trans : transB eqB = true := rfl
theorem eq_not_irrefl : irreflB eqB = false := rfl

/-- Symmetric does not imply transitive and does not imply
cotransitive: on `Fin 3`, the single symmetric pair `0 ~ 1`. -/
def pair01 : Fin 3 → Fin 3 → Bool :=
  fun x y => (x.val == 0 && y.val == 1) || (x.val == 1 && y.val == 0)
theorem pair01_symm : (∀ x y : Fin 3, pair01 x y = pair01 y x) := by
  intro x y
  obtain ⟨v, hv⟩ := x
  obtain ⟨w, hw⟩ := y
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have hw3 : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;> rcases hw3 with rfl | rfl | rfl <;> rfl
theorem pair01_not_trans :
    ¬ (∀ x y z : Fin 3, pair01 x y = true → pair01 y z = true →
        pair01 x z = true) := by
  intro h
  exact absurd (h 0 1 0 rfl rfl) (by decide)
theorem pair01_not_cotrans :
    ¬ (∀ x y : Fin 3, pair01 x y = true → ∀ z : Fin 3,
        pair01 x z = true ∨ pair01 z y = true) := by
  intro h
  rcases h 0 1 rfl 2 with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- Fence for this section: includes transitivity-versus-cotransitivity
separations in both directions (`neq_cotrans` / `neq_not_trans` on `Bool`,
and `dir01_trans` / `dir01_not_cotrans` on `Fin 3`). -/
theorem oriented_cotrans_not_symm :
    bCotrans cmOriented = true ∧ bSymm cmOriented = false := ⟨rfl, rfl⟩

/-! ## 25. obl.pdnf.morphism_class_initiality
Upstream bridges: `Aleph.PointedRelations.d2_initial`
(`fm/lean/Aleph/0.0.1.0.0.PointedRelations.lean`, restated and used
throughout `fm/lean/Aleph/0.0.2.0.0.PointedInitiality.lean`) and
`PrimDiff.D2_initial_pointed`. -/

/-- The declared primitive-difference carrier `d2` is initial in its
morphism class of pointed witnessed relations. -/
theorem pdnf_d2_initial :
    Aleph.PointedRelations.Initial Aleph.PointedRelations.d2 :=
  Aleph.PointedRelations.d2_initial

/-- The same initiality in function form: every pointed witnessed
target receives exactly the point-preserving map out of `D2`. -/
theorem pdnf_d2_initial_pointed {α : Type} (r : α → α → Prop) (a b : α)
    (h : r a b) :
    ∃ f : Bool → α,
      (f false = a ∧ f true = b ∧ ∀ x y, PrimDiff.D2 x y → r (f x) (f y)) ∧
      ∀ g : Bool → α, g false = a → g true = b → ∀ t, g t = f t :=
  PrimDiff.D2_initial_pointed r a b h

/-! ## 26. obl.pdnf.proof_relevant_witness_types
Absent upstream (recorded `open_upstream` in the PDNF contract),
proved locally. The witness family `W a b = Bool` carries two distinct
witnesses; its `Prop` collapse `Nonempty (W a b)` cannot distinguish
them, because any two elements of a `Prop` are equal. -/

/-- A Type-valued witness family with two distinct witnesses. -/
def WitFamily : Bool → Bool → Type := fun _ _ => Bool

theorem witness_multiplicity :
    ∃ w1 w2 : WitFamily false true, w1 ≠ w2 := ⟨false, true, Bool.false_ne_true⟩

theorem prop_collapse_loses_multiplicity :
    (∀ p q : Nonempty (WitFamily false true), p = q) ∧
    ¬ (∀ w1 w2 : WitFamily false true, w1 = w2) := by
  refine ⟨fun p q => Subsingleton.elim p q, ?_⟩
  intro h
  exact Bool.false_ne_true (h false true)

/-! ## 27. obl.rpnf.replay_is_deterministic
Absent upstream as a Lean theorem, proved locally. Replay is
`List.foldl` over a fixed step function; the relational characterization
`Run` (a run is built step by step from the initial state) determines
the terminal state, by induction on the run. The negative control uses
a non-commuting step: the two orders of the same two events reach
different terminal states. -/

/-- Step-by-step runs of a step function over an event list. -/
inductive Run {S E : Type} (step : S → E → S) : S → List E → S → Prop
  | nil (s : S) : Run step s [] s
  | cons {s : S} {e : E} {log : List E} {t : S} :
      Run step (step s e) log t → Run step s (e :: log) t

theorem run_eq_foldl {S E : Type} (step : S → E → S) :
    ∀ {init : S} {log : List E} {t : S},
      Run step init log t → t = log.foldl step init := by
  intro init log t h
  induction h with
  | nil s => rfl
  | cons h ih => exact ih

theorem run_unique {S E : Type} (step : S → E → S) {init : S}
    {log : List E} {t1 t2 : S} (h1 : Run step init log t1)
    (h2 : Run step init log t2) : t1 = t2 := by
  rw [run_eq_foldl step h1, run_eq_foldl step h2]

/-- Determinism in functional form: two replays of the same terms
(same step, same initial state, same event list) agree at the terminal
state and at every prefix, since both are the same `foldl`. -/
theorem replay_deterministic {S E : Type} (step : S → E → S) (init : S)
    (log : List E) {t1 t2 : S} (h1 : Run step init log t1)
    (h2 : Run step init log t2) :
    t1 = t2 ∧ t1 = log.foldl step init :=
  ⟨run_unique step h1 h2, run_eq_foldl step h1⟩

/-- Negative control: with the non-commuting step `s ↦ 2 * s + e`,
the orders `[1, 2]` and `[2, 1]` of the same events differ. -/
theorem replay_order_matters :
    [1, 2].foldl (fun s e : Nat => 2 * s + e) 0 ≠
      [2, 1].foldl (fun s e : Nat => 2 * s + e) 0 := by decide

/-! ## 28. obl.scnf.first_separation_costs_two_items
Absent upstream as a Lean theorem in this form (the SCNF contract
declares the measure; upstream `0.1.4.0.0.SeparationProgress` records
the underlying separation vocabulary), proved locally. A report that
separates two items takes two distinct values, so its codomain carries
at least two distinct report items; over `Fin n` this forces `2 ≤ n`. -/

theorem separation_needs_two_reports {X Y : Type} (f : X → Y) {a b : X}
    (h : f a ≠ f b) : ∃ y1 y2 : Y, y1 ≠ y2 :=
  ⟨f a, f b, h⟩

theorem separation_forces_two_le_fin {X : Type} (f : X → Fin n) {a b : X}
    (h : f a ≠ f b) : 2 ≤ n := by
  cases n with
  | zero => exact Fin.elim0 (f a)
  | succ m =>
    cases m with
    | zero =>
      exact absurd (Fin.ext (by
        have h1 : (f a).val < 1 := (f a).isLt
        have h2 : (f b).val < 1 := (f b).isLt
        omega)) h
    | succ k => exact Nat.le_add_left 2 k

/-! ## 29. obl.scnf.item_count_measure_admits_tied_minimizers
Absent upstream, proved locally. Task, on terms: separate items `0`
and `1` of `Fin 3` by a `Bool` report; the declared item-count measure
is the number of items reported `true`. The minimum count is `1`
(count `0` separates nothing), and two distinct minimizers attain it,
distinguished by the report at item `0`; on the fixed labelled carrier
a label-preserving isomorphism between report maps is equality, so the
two minimizers are not isomorphic on those terms. -/

/-- The declared measure: number of `true` reports over `Fin 3`. -/
def trueCount (f : Fin 3 → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat

def minimizerA : Fin 3 → Bool := fun i => i.val == 0
def minimizerB : Fin 3 → Bool := fun i => i.val == 1

theorem minimizerA_separates : minimizerA 0 ≠ minimizerA 1 := by decide
theorem minimizerB_separates : minimizerB 0 ≠ minimizerB 1 := by decide
theorem minimizerA_count : trueCount minimizerA = 1 := by decide
theorem minimizerB_count : trueCount minimizerB = 1 := by decide
theorem minimizers_distinct : minimizerA ≠ minimizerB := by
  intro h
  exact Bool.noConfusion (congrFun h 0)
theorem minimizers_minimal (f : Fin 3 → Bool) (h : f 0 ≠ f 1) :
    1 ≤ trueCount f := by
  unfold trueCount
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> simp [hf0, hf1] at h ⊢ <;> omega

/-- Genuinely non-isomorphic tied minimizers on `Fin 4`: separating `(0, 1)`
and `(0, 2)` by a `Bool` report requires at least 2 report values (both attain
image size `2`), yet `isoMinA` has fiber sizes `(1, 3)` while `isoMinB` has
fiber sizes `(2, 2)`, so NO domain/codomain bijection relates them. -/
def isoMinA : Fin 4 → Bool := fun i => i.val == 0
def isoMinB : Fin 4 → Bool := fun i => i.val == 0 || i.val == 3

def fiberCount (f : Fin 4 → Bool) (b : Bool) : Nat :=
  (if f 0 == b then 1 else 0) + (if f 1 == b then 1 else 0) +
  (if f 2 == b then 1 else 0) + (if f 3 == b then 1 else 0)

theorem isoMinA_separates : isoMinA 0 ≠ isoMinA 1 ∧ isoMinA 0 ≠ isoMinA 2 := by decide
theorem isoMinB_separates : isoMinB 0 ≠ isoMinB 1 ∧ isoMinB 0 ≠ isoMinB 2 := by decide

theorem isoMinA_fibers : fiberCount isoMinA true = 1 ∧ fiberCount isoMinA false = 3 := by decide
theorem isoMinB_fibers : fiberCount isoMinB true = 2 ∧ fiberCount isoMinB false = 2 := by decide

/-- No pair of bijections `(π : Fin 4 ≃ Fin 4, σ : Bool ≃ Bool)` transforms
`isoMinA` into `isoMinB`: the fiber cardinality of `isoMinA` at `true` is `1`,
whereas both fibers of `isoMinB` have cardinality `2`. -/
theorem tied_minimizers_non_isomorphic :
    ¬ ∃ (π : Fin 4 → Fin 4) (πInv : Fin 4 → Fin 4)
        (σ : Bool → Bool) (σInv : Bool → Bool),
        (∀ x, πInv (π x) = x) ∧ (∀ x, π (πInv x) = x) ∧
        (∀ b, σInv (σ b) = b) ∧ (∀ b, σ (σInv b) = b) ∧
        (∀ x, σ (isoMinA x) = isoMinB (π x)) := by
  rintro ⟨π, πInv, σ, σInv, hπL, hπR, hσL, hσR, heq⟩
  -- Wait: x satisfies isoMinA x = true iff x = 0, so only ONE x maps to σ true.
  have hOnly0 : ∀ x : Fin 4, isoMinB (π x) = σ true → x = 0 := by
    intro x hx
    have h1 := heq x
    rw [← h1] at hx
    have h2 : isoMinA x = true := by
      have := congrArg σInv hx
      simp [hσL] at this
      exact this
    match x, h2 with
    | ⟨0, _⟩, _ => rfl
    | ⟨1, _⟩, h2 => exact Bool.noConfusion h2
    | ⟨2, _⟩, h2 => exact Bool.noConfusion h2
    | ⟨3, _⟩, h2 => exact Bool.noConfusion h2
  -- Yet isoMinB takes BOTH `true` and `false` on at least two distinct indices!
  have hTwoTrue : ∃ u v : Fin 4, u ≠ v ∧ isoMinB u = true ∧ isoMinB v = true :=
    ⟨0, 3, by decide, rfl, rfl⟩
  have hTwoFalse : ∃ u v : Fin 4, u ≠ v ∧ isoMinB u = false ∧ isoMinB v = false :=
    ⟨1, 2, by decide, rfl, rfl⟩
  cases hσt : σ true with
  | true =>
    match hTwoTrue with
    | ⟨u, v, huv, hu, hv⟩ =>
      have hpu : πInv u = 0 := hOnly0 (πInv u) (by rw [hπR, hu, hσt])
      have hpv : πInv v = 0 := hOnly0 (πInv v) (by rw [hπR, hv, hσt])
      have : u = v := by
        calc u = π (πInv u) := (hπR u).symm
          _ = π (πInv v) := congrArg π (hpu.trans hpv.symm)
          _ = v := hπR v
      exact huv this
  | false =>
    match hTwoFalse with
    | ⟨u, v, huv, hu, hv⟩ =>
      have hpu : πInv u = 0 := hOnly0 (πInv u) (by rw [hπR, hu, hσt])
      have hpv : πInv v = 0 := hOnly0 (πInv v) (by rw [hπR, hv, hσt])
      have : u = v := by
        calc u = π (πInv u) := (hπR u).symm
          _ = π (πInv v) := congrArg π (hpu.trans hpv.symm)
          _ = v := hπR v
      exact huv this

/-! ## 30. obl.scnf.lexicographic_measure_is_unique_up_to_isomorphism
Absent upstream, proved locally. On terms: candidates carry a
lexicographic measure `(first stage, tie-break stage)` in `Nat × Nat`;
the tie-break stage is injective on the candidate list (that is the
declared strict tie-breaking). Two minimizers then have equal measures
by antisymmetry of the lexicographic order, and equal tie-break stages
give equality of the candidates themselves — uniqueness on the nose,
which is uniqueness up to the identity isomorphism on these terms. -/

/-- Lexicographic order on two-stage measures. -/
def lexLe (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

theorem lexLe_antisymm {p q : Nat × Nat} (h1 : lexLe p q)
    (h2 : lexLe q p) : p = q := by
  rcases h1 with h | ⟨h, hle⟩ <;> rcases h2 with h' | ⟨h', hle'⟩
  · omega
  · omega
  · omega
  · exact Prod.ext h (by omega)

theorem lexicographic_minimizer_unique {C : Type} (key : C → Nat × Nat)
    (tieInj : ∀ x y : C, (key x).2 = (key y).2 → (key x).1 = (key y).1 → x = y)
    {x y : C} (hx : ∀ z : C, lexLe (key x) (key z))
    (hy : ∀ z : C, lexLe (key y) (key z)) : x = y := by
  have hxy : key x = key y :=
    lexLe_antisymm (hx y) (hy x)
  exact tieInj x y (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)

/-! ## 31. obl.sernf.split_retraction_identity
Absent upstream, proved locally (the SERNF contract declares the
split/retraction pair). From `r ∘ s = id`, the composite `s ∘ r` is
idempotent, and its fixed points are exactly its image. -/

theorem split_retraction_idempotent {α β : Type} (s : α → β) (r : β → α)
    (h : ∀ x, r (s x) = x) : (s ∘ r) ∘ (s ∘ r) = s ∘ r := by
  funext y
  show s (r (s (r y))) = s (r y)
  rw [h (r y)]

theorem split_retraction_image_iff_fixed {α β : Type} (s : α → β)
    (r : β → α) (h : ∀ x, r (s x) = x) (y : β) :
    (∃ z, s (r z) = y) ↔ s (r y) = y := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    show s (r (s (r z))) = s (r z)
    rw [h (r z)]
  · intro hy
    exact ⟨y, hy⟩

/-! ## 32. obl.wdnf.support_size_floor
Upstream bridge for the distinctness step: `PrimDiff.irrefl_witness_ne`
(and `Aleph` `CarrierCut.irrefl_witness_ne`). The cardinality floor is
proved locally: an irreflexive witnessed difference on `Fin 1` or
`Fin 0` does not exist, and a witnessed pair spans a two-element
support list. -/

theorem support_floor_distinct {α : Type} {r : α → α → Prop}
    (hirr : ∀ x, ¬ r x x) {a b : α} (h : r a b) : a ≠ b :=
  PrimDiff.irrefl_witness_ne (r := r) (fun x hx => hirr x hx) h

theorem support_list_card_two {α : Type} {a b : α} (hab : a ≠ b) :
    [a, b].Nodup ∧ [a, b].length = 2 :=
  ⟨by simp [hab], rfl⟩

theorem no_witness_on_fin_one (r : Fin 1 → Fin 1 → Prop)
    (hirr : ∀ x, ¬ r x x) : ∀ a b, ¬ r a b := by
  intro a b hab
  have hab2 : a = b := by
    apply Fin.ext
    have h1 : a.val < 1 := a.isLt
    have h2 : b.val < 1 := b.isLt
    omega
  subst hab2
  exact hirr a hab

theorem no_witness_on_fin_zero (_r : Fin 0 → Fin 0 → Prop) :
    ∀ _a : Fin 0, False := fun a => Fin.elim0 a

/-! ## 33. obl.narnf.boxed_law_two
NOT BRIDGED to an upstream Lean theorem: the cited ref `002_s_n` is a
folder/strand name, and TFQ-0510 in `dag/derivations/05_mssn_sn/`
records the boxed laws as design rules with no Lean statement (see the
module header for the recheck at post-#1730 main). The theorem below is scoped to the Boxed Law 2 statement recorded
in `docs/normal_forms/sn/README.md` (lines 55, 78-79) and in the
contract `nf.epistemic.nar_nf`'s formal statement: a derivation step is
in the form when every generative source in its provenance list is
endogenous; a step whose provenance list contains an external
generative source is not in the form. A Lean statement of both boxed
laws is supplied in `BoxedLawsStatement.lean` (`NF-48`); the laws
remain design rules there, stated as propositions, not proved, and
this obligation remains open. -/

/-- Provenance tag for a generative source, per the contract's
validation criteria (generating authorities in the provenance graph
belong to Genesis, or do not). -/
inductive SourceTag where
  | endogenous
  | external
deriving DecidableEq

/-- The contract's form, for a finite provenance list: every generative
source is endogenous. -/
def narForm (provenance : List SourceTag) : Prop :=
  ∀ t ∈ provenance, t = SourceTag.endogenous

theorem boxed_law_two_scoped (provenance : List SourceTag)
    (h : narForm provenance) :
    SourceTag.external ∉ provenance := by
  intro hmem
  have := h SourceTag.external hmem
  cases this

theorem boxed_law_two_rejects_external :
    ¬ narForm [SourceTag.endogenous, SourceTag.external] := by
  intro h
  have := h SourceTag.external (by simp)
  cases this

/-! ## AONF two-rule in the form of the historical source -/

open WitnessedDifference.PrimitivePassage in
/-- The statement of `two_rule` in the archived 19L57G1 `PrimitivePassage.lean`
(`atlas/ANA-300-TFQM/lean4/PrimitivePassage.lean`), derived from the ported theorem. -/
theorem aonf_two_rule_source_form (s : PState) (i j : Nat) (hobst : obstP s i j = true)
    (hij : i ≠ j) (hi : i < s.occ.length) (_hprot : (i, j) ∈ s.prot) :
    repairFamily s i j ≠ [] ∨
      (repairFamily s i j = [] ∧ extensionProposals s i j ≠ []) := by
  cases h : repairFamily s i j with
  | nil =>
      rcases two_rule s i j hobst hij hi with h' | ⟨_, h'⟩
      · exact absurd h h'
      · exact Or.inr ⟨rfl, List.ne_nil_of_mem h'⟩
  | cons a l => exact Or.inl (List.cons_ne_nil a l)

#print axioms aonf_two_rule_source_form

/-- Uniform old-image law, same statement as `SnTheorems.old_image_base`, proved without
`Classical.choice`. -/
theorem sernf_old_image_base (n : Nat) (p : SnCarrier.BasePresentation) :
    SnCarrier.retractionDownMap n (SnCarrier.sectionLift n p) = .accepted p.toPresentation := by
  have h : (n == n) = true := Nat.beq_refl n
  cases p with
  | ground g => exact ite_eq_left h
  | supplied s => exact ite_eq_left h
  | relation r => cases r <;> exact ite_eq_left h

#print axioms sernf_old_image_base

end NormalForms.AlephObligationBridges

#print axioms NormalForms.AlephObligationBridges.station_order_changes_transition
#print axioms NormalForms.AlephObligationBridges.cm_pair02_fails_cotrans
#print axioms NormalForms.AlephObligationBridges.unit_no_countermodel
#print axioms NormalForms.AlephObligationBridges.bool_ne_apartness_local
#print axioms NormalForms.AlephObligationBridges.identification_always_collides
#print axioms NormalForms.AlephObligationBridges.identification_fiber_has_two
#print axioms NormalForms.AlephObligationBridges.collision_becomes_obstruction_under_irreflexivity
#print axioms NormalForms.AlephObligationBridges.every_bool_rel_is_rel2
#print axioms NormalForms.AlephObligationBridges.count_trans
#print axioms NormalForms.AlephObligationBridges.apart_classification
#print axioms NormalForms.AlephObligationBridges.asymm_implies_irrefl
#print axioms NormalForms.AlephObligationBridges.pair01_not_cotrans
#print axioms NormalForms.AlephObligationBridges.pdnf_d2_initial
#print axioms NormalForms.AlephObligationBridges.pdnf_d2_initial_pointed
#print axioms NormalForms.AlephObligationBridges.witness_multiplicity
#print axioms NormalForms.AlephObligationBridges.prop_collapse_loses_multiplicity
#print axioms NormalForms.AlephObligationBridges.run_unique
#print axioms NormalForms.AlephObligationBridges.replay_order_matters
#print axioms NormalForms.AlephObligationBridges.separation_forces_two_le_fin
#print axioms NormalForms.AlephObligationBridges.minimizers_minimal
#print axioms NormalForms.AlephObligationBridges.lexicographic_minimizer_unique
#print axioms NormalForms.AlephObligationBridges.split_retraction_idempotent
#print axioms NormalForms.AlephObligationBridges.split_retraction_image_iff_fixed
#print axioms NormalForms.AlephObligationBridges.support_floor_distinct
#print axioms NormalForms.AlephObligationBridges.no_witness_on_fin_one
#print axioms NormalForms.AlephObligationBridges.boxed_law_two_scoped
#print axioms NormalForms.AlephObligationBridges.station_order_one_valid
#print axioms NormalForms.AlephObligationBridges.cm_total_fails_irrefl
#print axioms NormalForms.AlephObligationBridges.cm_oriented_cotrans
#print axioms NormalForms.AlephObligationBridges.cm_pair02_irrefl
#print axioms NormalForms.AlephObligationBridges.cm_pair02_symm
#print axioms NormalForms.AlephObligationBridges.allRel2_length
#print axioms NormalForms.AlephObligationBridges.count_irrefl
#print axioms NormalForms.AlephObligationBridges.count_apart
#print axioms NormalForms.AlephObligationBridges.irrefl_symm_classification
#print axioms NormalForms.AlephObligationBridges.d2_asymm
#print axioms NormalForms.AlephObligationBridges.neq_not_asymm
#print axioms NormalForms.AlephObligationBridges.eq_trans
#print axioms NormalForms.AlephObligationBridges.pair01_symm
#print axioms NormalForms.AlephObligationBridges.pair01_not_trans
#print axioms NormalForms.AlephObligationBridges.oriented_cotrans_not_symm
#print axioms NormalForms.AlephObligationBridges.run_eq_foldl
#print axioms NormalForms.AlephObligationBridges.replay_deterministic
#print axioms NormalForms.AlephObligationBridges.separation_needs_two_reports
#print axioms NormalForms.AlephObligationBridges.minimizerA_separates
#print axioms NormalForms.AlephObligationBridges.minimizerA_count
#print axioms NormalForms.AlephObligationBridges.minimizers_distinct
#print axioms NormalForms.AlephObligationBridges.lexLe_antisymm
#print axioms NormalForms.AlephObligationBridges.support_list_card_two
#print axioms NormalForms.AlephObligationBridges.no_witness_on_fin_zero
#print axioms NormalForms.AlephObligationBridges.boxed_law_two_rejects_external
#print axioms NormalForms.AlephObligationBridges.station_order_two_valid
#print axioms NormalForms.AlephObligationBridges.station_order_same_states
#print axioms NormalForms.AlephObligationBridges.cm_total_symm
#print axioms NormalForms.AlephObligationBridges.cm_total_cotrans
#print axioms NormalForms.AlephObligationBridges.cm_oriented_irrefl
#print axioms NormalForms.AlephObligationBridges.cm_oriented_fails_symm
#print axioms NormalForms.AlephObligationBridges.bool_irrefl_symm_implies_cotrans
#print axioms NormalForms.AlephObligationBridges.allRel2_nodup
#print axioms NormalForms.AlephObligationBridges.count_symm
#print axioms NormalForms.AlephObligationBridges.count_irrefl_symm
#print axioms NormalForms.AlephObligationBridges.d2_trans
#print axioms NormalForms.AlephObligationBridges.d2_not_symm
#print axioms NormalForms.AlephObligationBridges.neq_irrefl
#print axioms NormalForms.AlephObligationBridges.neq_symm
#print axioms NormalForms.AlephObligationBridges.neq_cotrans
#print axioms NormalForms.AlephObligationBridges.neq_not_trans
#print axioms NormalForms.AlephObligationBridges.eq_not_irrefl
#print axioms NormalForms.AlephObligationBridges.dir01_trans
#print axioms NormalForms.AlephObligationBridges.dir01_not_cotrans
#print axioms NormalForms.AlephObligationBridges.minimizerB_separates
#print axioms NormalForms.AlephObligationBridges.minimizerB_count
#print axioms NormalForms.AlephObligationBridges.isoMinA_separates
#print axioms NormalForms.AlephObligationBridges.isoMinB_separates
#print axioms NormalForms.AlephObligationBridges.isoMinA_fibers
#print axioms NormalForms.AlephObligationBridges.isoMinB_fibers
#print axioms NormalForms.AlephObligationBridges.tied_minimizers_non_isomorphic
