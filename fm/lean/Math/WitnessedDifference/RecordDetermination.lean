import WitnessedDifference.UniversalImageDescent

/-!
# Record-relative determination: a pointwise operator on propositions

Source: CW (github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, file
`papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`
(`Determined`, `determined_is_true`, `positive_introspection`, `own_record_is_determined`,
`refinement_preserves_determination`, `fiber_soundness_is_maximal`). This module is a Lean 4.33
core-only reconstruction, not a copy: it is universe-polymorphic, it states the bridge to the
Omega operator `allAlong` first, and it derives the gate statement from the existing
maximality theorem instead of re-deriving it.

Layer: formal distinction. A pointwise operator on propositions relative to a supplied record
map. It is not an epistemic, institutional or authority claim, not a structural obstruction and
not an operational specification. DER-11 (function-level factorization through a finite report decoding iff fiber-constant,
which the legacy registry labels knows-iff-determined) is a different statement: it concerns
functions, whereas `Determined` here is a pointwise operator on propositions.

Content. `Determined r p x` states `forall y, r y = r x -> p y`.
`determined_eq_allAlong` states it is definitionally equal to `UniversalImageDescent.allAlong r p (r x)`.
`determined_factive` states `Determined r p x -> p x`.
`determined_positive_introspection` states `Determined r p x -> Determined r (Determined r p) x`.
`own_record_determined` states `Determined r (fun y => r y = r x) x`.
`determined_refinement` states that if `s x = s y -> r x = r y` for all `x y` then
`Determined r p x -> Determined s p x`. `refinement_of_preservation` is its converse:
if every determined proposition of `r` is determined by `s`, then `s` refines `r`.
`gate_sound_determined` derives `gate (r x) -> Determined r safe x` from a sound gate, using
`allAlong_maximal`; `gate_sound_greatest` states that the gate `allAlong r safe` on records is itself sound and lies above every sound gate on records (order: pointwise implication). It is exactly `allAlong_greatest_sound` applied to `r` and `safe`: an instance of the imported statement in the record vocabulary, nothing new is derived.
Extras: `determined_fiber_constant` (determination is constant on record fibers),
`determined_negative_introspection` (constructive form
`not Determined r p x -> Determined r (fun y => not Determined r p y) x`),
`determined_and` (conjunction), `determined_mono` (monotone in the proposition).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* The record map `r` and the propositions `p`, `safe` and the gate are supplied, not built.
* No procedure to enumerate a fiber is given or claimed.
* Propositions are `Prop`-valued; no decidability is assumed.

Restated. The legacy types are `Type`; here they are universe-polymorphic. The legacy gate
statement is derived from `allAlong_maximal` rather than re-derived. The converse
`refinement_of_preservation` is new relative to the source (it is true, so the legacy
one-directional statement is not the whole picture); the strictness of the forward direction
is the fixture `finer_determines_more`.

Left out: nothing listed in the spec. No claim is made that `Determined` captures any
agent-level notion; it is the forall-along-the-record operator evaluated at `r x`.

Negative fixtures (on `Bool` with the constant record to `Unit`):
`truth_without_determination` (`p` holds at a point yet is not determined: the record merges
it with a point where `p` fails, so factivity has no converse);
`finer_determines_more` (the identity record determines a proposition the constant record
does not, so refinement is strict and the forward direction has no converse at the level of
single propositions); `unsound_gate_not_determined` (a gate that accepts a record whose fiber
holds an unsafe point: the gate statement fails without soundness).

No minimum is claimed. The gate statement is an order-theoretic greatest-sound-gate statement
(pointwise implication on records), not a cost minimum.
-/

namespace WitnessedDifference.RecordDetermination

universe u v w

open WitnessedDifference.UniversalImageDescent

/-- `p` holds at every state with the same record as `x`. -/
def Determined {X : Type u} {O : Type v} (r : X → O) (p : X → Prop) (x : X) : Prop :=
  ∀ y, r y = r x → p y

theorem determined_eq_allAlong {X : Type u} {O : Type v} (r : X → O) (p : X → Prop)
    (x : X) : Determined r p x = allAlong r p (r x) :=
  rfl

theorem determined_factive {X : Type u} {O : Type v} {r : X → O} {p : X → Prop} {x : X}
    (h : Determined r p x) : p x :=
  h x rfl

theorem determined_positive_introspection {X : Type u} {O : Type v} {r : X → O}
    {p : X → Prop} {x : X} (h : Determined r p x) :
    Determined r (Determined r p) x :=
  fun _ hy z hz => h z (hz.trans hy)

theorem own_record_determined {X : Type u} {O : Type v} (r : X → O) (x : X) :
    Determined r (fun y => r y = r x) x :=
  fun _ hy => hy

theorem determined_refinement {X : Type u} {O : Type v} {P : Type w} {r : X → O}
    {s : X → P} (hs : ∀ x y, s x = s y → r x = r y) {p : X → Prop} {x : X}
    (h : Determined r p x) : Determined s p x :=
  fun y hy => h y (hs y x hy)

theorem refinement_of_preservation {X : Type u} {O : Type v} {P : Type w} (r : X → O)
    (s : X → P)
    (H : ∀ (p : X → Prop) (x : X), Determined r p x → Determined s p x) :
    ∀ x y, s x = s y → r x = r y :=
  fun x y hxy => (H (fun z => r z = r x) x (own_record_determined r x) y hxy.symm).symm

theorem gate_sound_determined {X : Type u} {O : Type v} (r : X → O) (safe : X → Prop)
    (gate : O → Prop) (hsound : ∀ x, gate (r x) → safe x) (x : X) :
    gate (r x) → Determined r safe x :=
  fun hx => allAlong_maximal r safe gate hsound (r x) hx

/-- Instance of the imported `allAlong_greatest_sound` at `r` and `safe`, restated for gates on
records; no new content. -/
theorem gate_sound_greatest {X : Type u} {O : Type v} (r : X → O) (safe : X → Prop) :
    (∀ x, allAlong r safe (r x) → safe x) ∧
      ∀ gate : O → Prop, (∀ x, gate (r x) → safe x) →
        ∀ y, gate y → allAlong r safe y :=
  allAlong_greatest_sound r safe

theorem determined_fiber_constant {X : Type u} {O : Type v} (r : X → O) (p : X → Prop)
    (x x' : X) (h : r x = r x') : Determined r p x ↔ Determined r p x' :=
  ⟨fun hp y hy => hp y (hy.trans h.symm), fun hp y hy => hp y (hy.trans h)⟩

theorem determined_negative_introspection {X : Type u} {O : Type v} {r : X → O}
    {p : X → Prop} {x : X} (h : ¬ Determined r p x) :
    Determined r (fun y => ¬ Determined r p y) x :=
  fun y hy hy' => h ((determined_fiber_constant r p x y hy.symm).mpr hy')

theorem determined_and {X : Type u} {O : Type v} (r : X → O) (p q : X → Prop) (x : X) :
    Determined r (fun y => p y ∧ q y) x ↔ Determined r p x ∧ Determined r q x :=
  allAlong_and r p q (r x)

theorem determined_mono {X : Type u} {O : Type v} {r : X → O} {p q : X → Prop}
    (hpq : ∀ y, p y → q y) {x : X} (h : Determined r p x) : Determined r q x :=
  fun y hy => hpq y (h y hy)

/-! ## Negative fixtures (Bool states) -/

/-- The proposition "the state is `true`". -/
def isTrue (b : Bool) : Prop := b = true

/-- The constant record: every state gets the same report. -/
def constRec : Bool → Unit := fun _ => ()

theorem truth_without_determination :
    isTrue true ∧ ¬ Determined constRec isTrue true :=
  ⟨rfl, fun h => Bool.false_ne_true (h false rfl)⟩

theorem finer_determines_more :
    (∀ x y : Bool, id x = id y → constRec x = constRec y) ∧
      Determined (id : Bool → Bool) isTrue true ∧ ¬ Determined constRec isTrue true :=
  ⟨fun _ _ _ => rfl, fun _ hy => hy, (truth_without_determination).2⟩

theorem unsound_gate_not_determined :
    (¬ ∀ x, (fun _ : Unit => True) (constRec x) → isTrue x) ∧
      (fun _ : Unit => True) (constRec false) ∧ ¬ Determined constRec isTrue false :=
  ⟨fun h => Bool.false_ne_true (h false trivial), trivial,
   fun h => Bool.false_ne_true (h false rfl)⟩

end WitnessedDifference.RecordDetermination
