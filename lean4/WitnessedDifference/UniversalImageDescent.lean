import WitnessedDifference.Descent

/-!
# The forall-along-q image of a predicate and its adjunction with pullback

Source: LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, path
`papers/100_role_non_impersonation_and_authority_preservation/lean4/AuthorityDescent.lean`
(`lawvere_adjunction`, `descent_soundness`, `descent_maximality`,
`exact_preservation_iff_fiber_constant`, `descent_composition`,
`descent_conjunction`, `mixed_fiber_obstruction`); the PFP file
`papers/non_pfp/012_role_non_impersonation_and_authority_preservation/lean4/AuthorityDescent.lean`
at revision `8050c66900899771766f33e8f5fdd200b7dd9120` is a byte-identical mirror
(checked with `diff`). This module is a Lean 4.33 core-only reconstruction, not a
copy: the definitions have other names, are universe-polymorphic, and the proofs are
term-mode or short tactic scripts of our own.

Layer: formal distinction. It is an order-theoretic statement about predicates along a
given map `q : X -> Y`. It is not an authority, permission or institutional claim, not
a structural obstruction beyond the cited one, and not an operational specification.

Content. `allAlong q A y` states that `A` holds at every `x` with `q x = y`.
`allAlong_adjunction` states `(forall x, B (q x) -> A x) <-> (forall y, B y -> allAlong q A y)`.
`allAlong_sound` states `allAlong q A (q x) -> A x`; `allAlong_maximal` states every sound
`B` lies below `allAlong q A`; `allAlong_greatest_sound` carries both halves in one
statement. `allAlong_exact_iff` states that `allAlong q A (q x) <-> A x` for all `x`
holds exactly when `A` is `PropFiberConstant`. `propFiberConstant_iff_descent` relates
this to the imported `WitnessedDifference.Descent.FiberConstant` for Bool-valued
reports. `allAlong_comp` states `allAlong (r o q) A z <-> allAlong r (allAlong q A) z`;
`allAlong_and` states the same for conjunction.

Off the image of `q`, `allAlong q A y` holds vacuously (`allAlong_off_image`, and the
decided fixture `offImage_vacuous`): `allAlong` says nothing about a report that no
state produces, even if `A` holds nowhere.

Mixed-fiber obstruction: when a fibre holds both an `A`-state and a non-`A`-state, no
predicate on `Y` reproduces `A` there. That statement is CITED, not restated, from
`ZeroEquivalence.unary_no_factor_of_witness` (lean4/ZeroEquivalence.lean); this module
does not import or restate it. What is carried here is its effect on `allAlong`
(`mixed_fiber_exact_fails`).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Predicates are `Prop`-valued; no decidability is assumed.
* The report map `q` is given, not constructed.
* The bridge theorem uses Bool-valued reports, with `a x = true` as the predicate.

Restated. The legacy `all_q`, `FiberConstant`, `entails` and `pullback` are renamed
`allAlong`, `PropFiberConstant` and written inline; `PropFiberConstant` is not named
`FiberConstant` because that name exists in `WitnessedDifference.Descent`. The legacy
types are `Type`; here they are universe-polymorphic (`Type u`, `Type v`, `Type w`). The legacy
`descent_composition` is stated with `all_q q2 (all_q q1 A) z <-> all_q (q2 o q1) A z`;
here the direction is swapped. The legacy file's text carries an authority reading;
none is kept. The Iff-form theorems below use no `simp` and no `rw` with propositional
equalities and are axiom-free.

Left out: equality forms between functions (`allAlong (r o q) A = ...`); they would
need funext and propext, and the Iff forms already carry the content. The existential
left adjoint (image of a predicate) is not part of the source.

Negative fixtures. `offImage_vacuous` decides the off-image vacuity;
`mixed_fiber_exact_fails` shows exact descent fails on a mixed fibre (so the
hypothesis of `allAlong_exact_iff` matters); `disjunction_not_distributed` shows the
disjunction analogue of `allAlong_and` is false, so only conjunction is carried.

No minimum is claimed. The maximality statement is an order-theoretic greatest element
among sound predicates on `Y`, ordered by pointwise implication, not a cost minimum.
-/

namespace WitnessedDifference.UniversalImageDescent

universe u v w

/-- `A` holds at every state that produces the report `y`. -/
def allAlong {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=
  ∀ x, q x = y → A x

/-- `A` takes equivalent values on states with equal reports (Prop-valued). -/
def PropFiberConstant {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) : Prop :=
  ∀ x x', q x = q x' → (A x ↔ A x')

theorem allAlong_adjunction {X : Type u} {Y : Type v} (q : X → Y)
    (A : X → Prop) (B : Y → Prop) :
    (∀ x, B (q x) → A x) ↔ (∀ y, B y → allAlong q A y) :=
  ⟨fun h y (hy : B y) x (hx : q x = y) => h x (hx.symm ▸ hy),
   fun h x hx => h (q x) hx x rfl⟩

theorem allAlong_sound {X : Type u} {Y : Type v} (q : X → Y)
    (A : X → Prop) (x : X) : allAlong q A (q x) → A x :=
  fun h => h x rfl

theorem allAlong_maximal {X : Type u} {Y : Type v} (q : X → Y)
    (A : X → Prop) (B : Y → Prop) (hB : ∀ x, B (q x) → A x) :
    ∀ y, B y → allAlong q A y :=
  (allAlong_adjunction q A B).mp hB

theorem allAlong_greatest_sound {X : Type u} {Y : Type v} (q : X → Y)
    (A : X → Prop) :
    (∀ x, allAlong q A (q x) → A x) ∧
      ∀ B : Y → Prop, (∀ x, B (q x) → A x) → ∀ y, B y → allAlong q A y :=
  ⟨allAlong_sound q A, allAlong_maximal q A⟩

theorem allAlong_exact_iff {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) :
    (∀ x, allAlong q A (q x) ↔ A x) ↔ PropFiberConstant q A :=
  ⟨fun h x x' hq =>
     ⟨fun hx => (h x').mp (hq ▸ (h x).mpr hx),
      fun hx' => (h x).mp (hq.symm ▸ (h x').mpr hx')⟩,
   fun h x =>
     ⟨allAlong_sound q A x,
      fun hx x' hx' => (h x x' hx'.symm).mp hx⟩⟩

theorem propFiberConstant_iff_descent {X : Type u} {Y : Type v} (q : X → Y)
    (a : X → Bool) :
    PropFiberConstant q (fun x => a x = true) ↔
      WitnessedDifference.Descent.FiberConstant q a := by
  constructor
  · intro h l r hq
    have hh := h l r hq
    have h1 := hh.mp
    have h2 := hh.mpr
    cases hl : a l <;> cases hr : a r
    · rfl
    · exact Bool.noConfusion (hl.symm.trans (h2 hr))
    · exact Bool.noConfusion (hr.symm.trans (h1 hl))
    · rfl
  · intro h x x' hq
    have hh := h hq
    exact ⟨fun hx => hh.symm.trans hx, fun hx => hh.trans hx⟩

theorem allAlong_comp {X : Type u} {Y : Type v} {Z : Type w}
    (q : X → Y) (r : Y → Z) (A : X → Prop) (z : Z) :
    allAlong (r ∘ q) A z ↔ allAlong r (allAlong q A) z :=
  ⟨fun h y hy x hx => h x (by subst hx; exact hy),
   fun h x hx => h (q x) hx x rfl⟩

theorem allAlong_and {X : Type u} {Y : Type v} (q : X → Y)
    (A B : X → Prop) (y : Y) :
    allAlong q (fun x => A x ∧ B x) y ↔ allAlong q A y ∧ allAlong q B y :=
  ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
   fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem allAlong_off_image {X : Type u} {Y : Type v} (q : X → Y)
    (A : X → Prop) (y : Y) (hy : ∀ x, q x ≠ y) : allAlong q A y :=
  fun x hx => absurd hx (hy x)

/-! ## Fixtures -/

/-- One state, two possible reports; the map reaches only `true`. -/
def onePoint : Unit → Bool := fun _ => true

theorem offImage_vacuous :
    allAlong onePoint (fun _ => False) false ∧
      ¬ allAlong onePoint (fun _ => False) true :=
  ⟨allAlong_off_image onePoint _ false (fun _ h => Bool.noConfusion h),
   fun h => h () rfl⟩

/-- Two states, one report. -/
def collapse : Bool → Unit := fun _ => ()

theorem mixed_fiber_exact_fails :
    ¬ PropFiberConstant collapse (fun x => x = true) ∧
      ¬ allAlong collapse (fun x => x = true) (collapse true) ∧
      (fun x : Bool => x = true) true :=
  ⟨fun h => Bool.noConfusion ((h true false rfl).mp rfl),
   fun h => Bool.noConfusion (h false rfl),
   rfl⟩

theorem disjunction_not_distributed :
    allAlong collapse (fun x => x = true ∨ x = false) () ∧
      ¬ (allAlong collapse (fun x => x = true) () ∨
         allAlong collapse (fun x => x = false) ()) :=
  ⟨fun x _ => by cases x; exact Or.inr rfl; exact Or.inl rfl,
   fun h => h.elim (fun h1 => Bool.noConfusion (h1 false rfl))
                   (fun h2 => Bool.noConfusion (h2 true rfl))⟩

end WitnessedDifference.UniversalImageDescent
