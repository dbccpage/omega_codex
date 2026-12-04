/-!
# Identification obstruction criterion

Source: H3V7N5QF at revision e38945d, path `lean4/H3V7N5QF/Basic.lean`
(`image_loop_iff`, `identification_obstructed_iff`, `loop_survives_replacement`,
`loop_survives_additions`, `only_removal_restores`). The source imports Mathlib and
closes `only_removal_restores` by `by_contra`; this module is a Lean 4.33 core-only
reconstruction with no `Finset` and no `Classical`.

Layer: formal distinction only. Nothing here is a structural obstruction over a
comparison class, an operational specification, or a performed witnessing.

Content. `R x y` reads "`x r y` is asserted"; `Legal R` says no `x r x` is asserted.
`Image q R` is what is asserted after each term `x` is replaced by `q x`. The module
states that an image has a loop exactly when `q` merges the two ends of an asserted
pair, and that for a legal `R`, merging `v` into `u` creates a loop exactly when
`R u v` or `R v u`. Once asserted, a loop survives every replacement and every
addition, so a legal relation can be reached from one with a loop only by removing
an assertion.

Constructive restatement. The source's `only_removal_restores` takes `¬ Legal R`
and returns an explicit missing pair; that step needs excluded middle. Here the
explicit-pair form takes a loop witness `∃ x, R x x`, and the `¬ Legal R` form
returns only the double negation of the missing pair.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `DecidableEq T` (explicit instance argument of `merge` and every theorem using it):
  deciding whether a term is the one being identified.

Left out on purpose: independence of `bra` (that is
`TorsorAndOperations.offdiag_nonempty_iff`).

Negative fixtures on `Fin 3` with `Bool` tables, decided by `decide`:
`fixtureA` is legal with `0 r 1`, and merging `1` into `0` gives a loop;
`fixtureB` is legal with `0 r 1` and `1 r 2` but no pair between `0` and `2`,
and merging `2` into `0` stays legal.

No minimum is claimed, so no task, comparison class or cost applies.
-/

namespace WitnessedDifference.IdentificationObstruction

universe u v

variable {T : Type u} {U : Type v}

/-- For no term `x` is `x r x` asserted. -/
def Legal (R : T → T → Prop) : Prop := ∀ x, ¬ R x x

/-- What is asserted after every term `x` is replaced by `q x`. -/
def Image (q : T → U) (R : T → T → Prop) : U → U → Prop :=
  fun x' y' => ∃ x y, q x = x' ∧ q y = y' ∧ R x y

/-- Identifying `u` and `v`: `v` is replaced by `u`, every other term is kept. -/
def merge [DecidableEq T] (u v : T) (x : T) : T := if x = v then u else x

/-- A replacement makes some `x r x` asserted exactly when it merges the two ends of
an asserted pair. -/
theorem image_loop_iff (q : T → U) (R : T → T → Prop) :
    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x = q y :=
  ⟨fun ⟨_, x, y, hx, hy, hR⟩ => ⟨x, y, hR, hx.trans hy.symm⟩,
   fun ⟨x, y, hR, hq⟩ => ⟨q x, x, y, rfl, hq.symm, hR⟩⟩

/-- An image is legal exactly when the replacement keeps the two ends of every
asserted pair apart. -/
theorem legal_image_iff (q : T → U) (R : T → T → Prop) :
    Legal (Image q R) ↔ ∀ x y, R x y → q x ≠ q y :=
  ⟨fun h x y hR hq => h (q x) ⟨x, y, rfl, hq.symm, hR⟩,
   fun h _ ⟨x, y, hx, hy, hR⟩ => h x y hR (hx.trans hy.symm)⟩

theorem merge_self_left [DecidableEq T] (u v : T) : merge u v u = u := by
  unfold merge
  by_cases h : u = v
  · rw [if_pos h]
  · rw [if_neg h]

theorem merge_self_right [DecidableEq T] (u v : T) : merge u v v = u := by
  unfold merge
  rw [if_pos rfl]

/-- If an identification sends two different terms to one, they are the two
identified terms. -/
theorem merge_eq_merge [DecidableEq T] {u v x y : T} (hxy : x ≠ y)
    (h : merge u v x = merge u v y) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold merge at h
  by_cases hx : x = v
  · by_cases hy : y = v
    · exact absurd (hx.trans hy.symm) hxy
    · rw [if_pos hx, if_neg hy] at h
      exact Or.inr ⟨hx, h.symm⟩
  · by_cases hy : y = v
    · rw [if_neg hx, if_pos hy] at h
      exact Or.inl ⟨h, hy⟩
    · rw [if_neg hx, if_neg hy] at h
      exact absurd h hxy

/-- Obstruction of an identification: in a legal asserting, identifying `u` and `v`
makes some `x r x` asserted exactly when `u r v` or `v r u` is asserted. -/
theorem identification_obstructed_iff [DecidableEq T] {R : T → T → Prop} (h : Legal R)
    (u v : T) : (∃ w, Image (merge u v) R w w) ↔ (R u v ∨ R v u) := by
  rw [image_loop_iff]
  constructor
  · intro ⟨x, y, hR, hq⟩
    have hxy : x ≠ y := fun e => h y (e ▸ hR)
    cases merge_eq_merge hxy hq with
    | inl e => exact Or.inl (e.1 ▸ e.2 ▸ hR)
    | inr e => exact Or.inr (e.1 ▸ e.2 ▸ hR)
  · intro hR
    cases hR with
    | inl hR => exact ⟨u, v, hR, (merge_self_left u v).trans (merge_self_right u v).symm⟩
    | inr hR => exact ⟨v, u, hR, (merge_self_right u v).trans (merge_self_left u v).symm⟩

/-- In a legal asserting, the identification stays legal exactly when neither
`u r v` nor `v r u` is asserted. -/
theorem identification_legal_iff [DecidableEq T] {R : T → T → Prop} (h : Legal R)
    (u v : T) : Legal (Image (merge u v) R) ↔ (¬ R u v ∧ ¬ R v u) := by
  constructor
  · intro hl
    refine ⟨fun huv => ?_, fun hvu => ?_⟩
    · match (identification_obstructed_iff h u v).2 (Or.inl huv) with
      | ⟨w, hw⟩ => exact hl w hw
    · match (identification_obstructed_iff h u v).2 (Or.inr hvu) with
      | ⟨w, hw⟩ => exact hl w hw
  · intro ⟨huv, hvu⟩ w hw
    cases (identification_obstructed_iff h u v).1 ⟨w, hw⟩ with
    | inl e => exact huv e
    | inr e => exact hvu e

/-- Once `x r x` is asserted, every replacement of terms leaves `q x r q x` asserted. -/
theorem loop_survives_replacement (q : T → U) {R : T → T → Prop} {x : T} (hx : R x x) :
    Image q R (q x) (q x) :=
  ⟨x, x, rfl, rfl, hx⟩

/-- Once `x r x` is asserted, asserting more leaves it asserted. -/
theorem loop_survives_additions {R R' : T → T → Prop} (hsub : ∀ x y, R x y → R' x y)
    {x : T} (hx : R x x) : R' x x :=
  hsub x x hx

/-- From a loop witness, reaching a legal `R'` leaves an assertion of `R` missing
from `R'`: the loop itself. -/
theorem only_removal_restores {R R' : T → T → Prop} (hR : ∃ x, R x x) (hR' : Legal R') :
    ∃ x y, R x y ∧ ¬ R' x y :=
  match hR with
  | ⟨x, hx⟩ => ⟨x, x, hx, hR' x⟩

/-- From `¬ Legal R` alone, the missing assertion is carried only up to double
negation (no excluded middle). -/
theorem only_removal_restores_not_not {R R' : T → T → Prop} (hR : ¬ Legal R)
    (hR' : Legal R') : ¬ ¬ ∃ x y, R x y ∧ ¬ R' x y :=
  fun hcon => hR fun x hx => hcon ⟨x, x, hx, hR' x⟩

/-- Table for fixture A on `Fin 3`: only `0 r 1`. -/
def tableA (x y : Fin 3) : Bool := x == 0 && y == 1

/-- Table for fixture B on `Fin 3`: `0 r 1` and `1 r 2`, nothing between `0` and `2`. -/
def tableB (x y : Fin 3) : Bool := (x == 0 && y == 1) || (x == 1 && y == 2)

/-- Negative fixture A: a legal asserting with `0 r 1`; merging `1` into `0` gives a
loop at `0`. -/
theorem fixtureA :
    Legal (fun x y => tableA x y = true) ∧ tableA 0 1 = true ∧
      Image (merge 0 1) (fun x y => tableA x y = true) 0 0 := by
  refine ⟨?_, by decide, ⟨0, 1, by decide, by decide, by decide⟩⟩
  intro x
  revert x
  decide

/-- Negative fixture B: a legal asserting with `0 r 1`, `1 r 2` and no pair between
`0` and `2`; merging `2` into `0` stays legal. -/
theorem fixtureB :
    Legal (fun x y => tableB x y = true) ∧ tableB 0 1 = true ∧ tableB 1 2 = true ∧
      tableB 0 2 = false ∧ tableB 2 0 = false ∧
      Legal (Image (merge 0 2) (fun x y => tableB x y = true)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_⟩
  · intro x
    revert x
    decide
  · refine (legal_image_iff _ _).2 ?_
    intro x y
    revert x y
    decide

end WitnessedDifference.IdentificationObstruction
