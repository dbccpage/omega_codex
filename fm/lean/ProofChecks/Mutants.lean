/-
# ProofChecks — mutant refutations (negative controls)

## What this file is

Every theorem in the Aleph research modules named below could, in principle,
be vacuous or misstated: a definition might be empty, a hypothesis might be
unsatisfiable, or a "distinction" might collapse. A *mutant* is the statement
you get by flipping a real theorem into the false claim a careless reader (or
a careless author) might think was proved — dropping a negation, swapping a
direction, asserting the collapse the theorem forbids. Each mutant here is
named `M01`, `M02`, … inside one namespace per source module, and each one is
*refuted in Lean*: in the Yardstick group by a named theorem
`refutesMxx : ¬ Mxx`, in the other groups by `example (h : Mxx) : False`.

If a mutant could not be refuted, the corresponding real theorem would be
worthless. Refuting the mutant is the cheapest possible proof that the real
theorem has content.

## How to read it

* Groups are ordered by the source module they guard (see each section
  banner). `M`-numbers restart in every group; cite them as
  `Yardstick M03`, `Rebuild M05`, etc.
* The refutation proof is the whole content. There is no new mathematics
  here, and nothing else in the repository imports this file: it is a
  standalone check, compiled with the Aleph library on `LEAN_PATH`
  (Lean 4.35.0, core only, no Mathlib).
* The final section prints the axiom audit for the Yardstick group:
  every refutation must depend on no axioms beyond `propext` / `Quot.sound`.

## Why this used to be seven files, and why it is one now

The mutants were previously spread over
`Research/UnnamedStructure/C1/Mutants.lean` … `C6/ReviewMutants.lean`:
seven files, six near-identical names, directory names (`C1`–`C6`) that
meant nothing without the commit history, and no explanation anywhere of
what a mutant is. Nothing imported them and no lake target built them, so
the layout bought no modularity — it only hid the idea. One flat file with
named sections keeps every statement and refutation byte-for-byte in
meaning, keeps the namespaces (so no name collisions), and can be read
top to bottom by an engineer who has never seen this repository.

The better long-term option, if these checks are ever wanted in CI, is to
move each group into the test tree of the module it guards and add it to a
lake target; until someone does that, this file is the honest form:
one place, plainly labelled, no pretending to be a library.
-/

import Aleph.«0.0.2.5.4.Yardstick»
import Aleph.«0.0.2.5.0.UnnamedStructure»
import Aleph.«0.0.2.5.1.ApartFirst»
import Aleph.«1.1.0.0.199.QuantumFork»
import Aleph.«1.2.0.0.54.LocalDifference»
import Aleph.«0.0.2.5.3.Reflective»
import Aleph.«0.0.2.5.5.Rebuild»
import Aleph.«0.0.2.5.1.ApartFirst»
import Contextuality.ContextualModels
import Aleph.«1.1.0.0.200.HalfExchangeExtension»
import Aleph.«0.0.2.5.5.Rebuild»

/-! ## Yardstick — Aleph.«0.0.2.5.4.Yardstick»
    Namespace: `Aleph.Yardstick.Mutants` -/
/-! False-statement certificates for the fifteen Yardstick theorems.
These theorems are falsity certificates. Their own mutants drop the outer negation, giving the same M01-M15 statements.
Each corresponding file in mutants/ attempts to prove the false statement.
-/
namespace Aleph.Yardstick.Mutants
open Aleph.PointedRelations
open WitnessedDifference.Beginning

def M01 : Prop := ∀ P, localBill P ↔ ¬ Initial P
theorem refutesM01 : ¬ M01 := fun h =>
  (h oneOcc).mp oneOcc_local.1 oneOcc_initial

def M02 : Prop := ∀ B C : Bill Unit, (∃ m, C m) → ArbitraryInterprets B C
theorem refutesM02 : ¬ M02 := by
  intro h
  obtain ⟨f, hf⟩ := h (fun _ => False) (fun _ => True) ⟨(), trivial⟩
  exact hf () trivial

def M03 : Prop := ∀ A B C, A ⪯ B → B ⪯ C → C ⪯ A
theorem refutesM03 : ¬ M03 := fun h =>
  grammar_does_not_collapse.2.2
    (h trivialBill trivialBill localBill (interpretation_preorder.1 _)
      grammar_does_not_collapse.2.1)

def M04 : Prop := ∀ P Q, Build P Q → Q.a = Q.b
theorem refutesM04 : ¬ M04 := fun h => oneOcc_ne (h oneOcc oneOcc (.keep oneOcc))

def M05 : Prop := localBill ⪯ trivialBill
theorem refutesM05 : ¬ M05 := grammar_does_not_collapse.2.2

def M06 : Prop := localBill loop
theorem refutesM06 : ¬ M06 := fun h =>
  initial_a_ne_b ((local_iff_initial loop).mp h) rfl

def M07 : Prop := LeastNontrivial (fun _ => True) localBill
theorem refutesM07 : ¬ M07 := oneOcc_not_least.2.2.1

def M08 : Prop := ∀ P Q, spareBill P ↔ spareBill Q
theorem refutesM08 : ¬ M08 := by
  intro h
  have hs : spareBill spare :=
    ⟨rfl, true, fun e => Bool.noConfusion (show true = false from e)⟩
  obtain ⟨_, x, hx⟩ := (h spare loop).mp hs
  exact hx (by cases x; rfl)

def extraQuiver : PointedQuiver :=
  ⟨Unit, Option oneQuiver.V, fun o => some (oneQuiver.s o),
    fun o => some (oneQuiver.t o), ()⟩
def M09 : Prop := NoContainer extraQuiver
theorem refutesM09 : ¬ M09 := fun h => injection_adds_unoccupied.2 h.2.2.1

def M10 : Prop :=
  Supported (fun o => some (oneQuiver.s o)) (fun o => some (oneQuiver.t o))
theorem refutesM10 : ¬ M10 := injection_adds_unoccupied.2

def M11 : Prop := localBill s2
theorem refutesM11 : ¬ M11 := fun h => s2_not_initial.2 ((local_iff_initial s2).mp h)

def M12 : Prop := Local beginningBill
theorem refutesM12 : ¬ M12 := beginningBill_not_local

def M13 : Prop := NoOrder oneOcc
theorem refutesM13 : ¬ M13 := oneOcc_not_noOrder

def M14 : Prop := Reflective localBill loop
theorem refutesM14 : ¬ M14 := refutesM06

def M15 : Prop := ¬ inhabitedU0 boolU0
theorem refutesM15 : ¬ M15 := fun h => h u0_scope.2.1

end Aleph.Yardstick.Mutants

/-! ## UnnamedStructure — Aleph.«0.0.2.5.0.UnnamedStructure»
    Namespace: `Aleph.Unpointed.C2Mutants` -/
namespace Aleph.Unpointed.C2Mutants

local instance : DecidableEq boolModel.H := inferInstanceAs (DecidableEq Bool)

open Aleph.PointedRelations (Initial)
open WitnessedDifference.Beginning (oneOcc)
open WitnessedDifference.PointingExtraction (UniqueChoice)

def boolPair : PairLabel Bool :=
  ⟨false, true, by decide, by decide⟩
def emptyRel : Bool → Bool → Prop := fun _ _ => False

-- Each claim is a mutated statement. Its accompanying example refutes it.
def M01 : Prop :=
  (Quot.mk SamePair boolPair : UnorderedOccurrence Bool) ≠ Quot.mk SamePair boolPair.swapped
example (h : M01) : False := h (occurrence_forgets_labels boolPair)

def M02 : Prop := Nonempty (Ends Unit)
example (h : M02) : False := h.elim fun e => e.free () rfl

def M03 : Prop := ∃ e : Ends Bool, ∀ x y, emptyRel x y ↔ y = e.swap x
example (h : M03) : False := by
  obtain ⟨e, graph⟩ := h
  exact (graph false (e.swap false)).mpr rfl

def M04 : Prop := ∃ o q : boolModel.Orbit, o ≠ q
example (h : M04) : False := by
  obtain ⟨o, q, hne⟩ := h
  obtain ⟨u, hu⟩ := unique_occurrence boolModel
  exact hne ((hu o).trans (hu q).symm)

def M05 : Prop := ∃ f : Map boolModel boolModel, ∀ g : Map boolModel boolModel, g = f
example (h : M05) : False := raw_maps_not_unique boolModel boolModel h

def M06 : Prop := ∃ f g : MapClass boolModel boolModel, f ≠ g
example (h : M06) : False := by
  obtain ⟨f, g, hne⟩ := h
  obtain ⟨k, hk⟩ := unique_map_class boolModel boolModel
  exact hne ((hk f).trans (hk g).symm)

def M07 : Prop := InvariantSelection
example (h : M07) : False := no_invariant_selection h

def M08 : Prop := ¬ Initial (orient boolModel false)
example (h : M08) : False := h (orient_initial boolModel false)

open Aleph.PointedRelations (Hom comp idH)
def M09 : Prop :=
  ¬ ∃ (f : Hom (orient boolModel true) oneOcc) (g : Hom oneOcc (orient boolModel true)),
    comp g f = idH (orient boolModel true) ∧ comp f g = idH oneOcc
example (h : M09) : False := h (oriented_iso_oneOcc boolModel true)

def M10 : Prop :=
  ∃ pt : PairInput Bool → Bool × Bool,
    ∀ r : PairInput Bool, r.val (pt r).1 (pt r).2 ∧ (pt r).1 = (pt r).2
def boolGraph : Bool → Bool → Prop := fun x y => y = !x
def boolInput : PairInput Bool :=
  ⟨boolGraph, ⟨false, true, by decide, by unfold boolGraph; decide⟩⟩
example (h : M10) : False := by
  obtain ⟨pt, hp⟩ := h
  exact boolModel.ends.free (pt boolInput).1 ((hp boolInput).1.symm.trans (hp boolInput).2.symm)

def M11 : Prop :=
  ∃ f : Unit → Unit, ∀ i, False ∧ f i = ()
example (h : M11) : False := by
  obtain ⟨_, hf⟩ := h
  exact (hf ()).1

def M12 : Prop := FullSupport (fun x y : Bool => x = false ∧ y = true)
example (h : M12) : False := by
  obtain ⟨_, e, _⟩ := h true
  exact Bool.noConfusion e

def M13 : Prop :=
  (∃ z : Bool, (fun _ => ()) z = () ∧ (fun _ => ()) (!z) = ()) ↔ false = !false
example (h : M13) : False := Bool.noConfusion (h.mp ⟨false, rfl, rfl⟩)

def M14 : Prop :=
  ∃ (f : Bool → Unit) (g : Unit → Bool), ∀ x, g (f x) = x
example (h : M14) : False := by
  obtain ⟨f, g, inv⟩ := h
  exact Bool.noConfusion ((inv false).symm.trans (inv true))

def M15 : Prop := ∃ _a : boolModel.H, Nonempty (DecidableEq boolModel.H) ∧
    Aleph.PointedRelations.Irrefl (fun _ _ : boolModel.H => True)
example (h : M15) : False := by
  obtain ⟨a, _, ir⟩ := h
  exact ir a trivial

end Aleph.Unpointed.C2Mutants

/-! ## ApartFirst — Aleph.«0.0.2.5.1.ApartFirst»
    Namespace: `Aleph.Unpointed.ApartFirst.C3Mutants` -/
namespace Aleph.Unpointed.ApartFirst.C3Mutants

open WitnessedDifference.ApartnessSchemaPrices (DiffObs obsApart Cotrans Tri oriented_not_cotrans)
open WitnessedDifference.Beginning (beginningBill HasThird Forced bill_leaves_open)

def M01 : Prop :=
  ∀ S : Signature (Bool × Bool), Equivalence (Same S)
example (h : M01) : False := by
  obtain ⟨s, bad⟩ := same_can_fail_transitivity
  exact bad (fun _ _ _ => (h s).trans)

def M02 : Prop := ∃ S : Signature Unit, ¬ (∀ x y z, Same S x y → Same S y z → Same S x z)
example (h : M02) : False := by
  obtain ⟨_, bad⟩ := h
  exact bad (fun _ _ _ _ hyz => hyz)

def M03 : Prop := Nonempty (Ends Unit)
example (h : M03) : False := h.elim fun e => e.free () rfl

def M04 : Prop := ¬ Cotrans (U0.apartSignature boolModel).apart
example (h : M04) : False := h (single_orbit_apart boolModel).1

def M05 : Prop := ∀ r : Tri → Tri → Prop, Cotrans r
example (h : M05) : False := oriented_not_cotrans (h _)

def M06 : Prop := Forced beginningBill (fun p => ¬ HasThird p)
example (h : M06) : False := restricted_forcing_can_be_stronger.2 h

def M07 : Prop := ¬ HasUniqueMapsOn (⟨Unit, fun _ => boolModel⟩ : Catalog U0) boolModel
example (h : M07) : False :=
  h (@relative_unique_map_class _ boolModel (inferInstanceAs (DecidableEq Bool)))

def M08 : Prop := ∀ a b : TypePair, a = b
example (h : M08) : False := by
  obtain ⟨a, b, ne, _⟩ := distinction_at_type_level
  exact ne (h a b)

end Aleph.Unpointed.ApartFirst.C3Mutants

/-! ## QuantumFork — Aleph.«1.1.0.0.199.QuantumFork» + LocalDifference — Aleph.«1.2.0.0.54.LocalDifference»
    Namespace: `Aleph.Unpointed.QuantumFork.C4Mutants` -/
namespace Aleph.Unpointed.QuantumFork.C4Mutants

open Aleph.Unpointed.LocalDifference
open scoped WitnessedDifference.DropOneImports
open WitnessedDifference.DropOneImports (M2 halfStep1 scaledSwapG scaledSwapZ rational_swap_no_square_root M2.mul)
open WitnessedDifference.ShadowPhaseBlindDescent (fnSum mu2 dconj)
open WitnessedDifference.ContextParityCertificates (MargAB MargBC MargCA specker_needs_nonneg)

def M01 : Prop := ∃ r : boolModel.H → boolModel.H, ∀ x, r (r x) = boolModel.ends.swap x
example (h : M01) : False := no_internal_half_exchange boolModel h

def M02 : Prop := ∀ b, fourCycle (fourCycle (diagonalBit b)) = diagonalBit b
example (h : M02) : False := Bool.noConfusion (congrArg Prod.fst (h false))

def M03 : Prop := ∃ a b c d : Unit, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
example (h : M03) : False := by
  obtain ⟨⟨⟩, ⟨⟩, _, _, ab, _⟩ := h
  exact ab rfl

def M04 : Prop := ((0 : Int) - 0) * (0 - 0) = -1
example : ¬ M04 := by unfold M04; decide

def M05 : Prop := ((1 : Int) - 0) * (1 - 0) = -1
example : ¬ M05 := by unfold M05; decide

def M06 : Prop := ∃ a b : Int, a * a + b * b = 0 ∧ a * b + b * a = 1
example (h : M06) : False := by
  obtain ⟨a, b, hz, ho⟩ := h
  apply rational_swap_no_square_root (⟨a, b, b, a⟩ : M2 Int) 1 (by decide)
  change (⟨a * a + b * b, a * b + b * a, b * a + a * b, b * b + a * a⟩ : M2 Int) =
    ⟨0, 1, 1, 0⟩
  rw [Int.add_comm (b * a) (a * b), Int.add_comm (b * b) (a * a), hz, ho]

def M07 : Prop :=
  ∃ a b c d : Int, a * a + b * c = 0 ∧ a * b + b * d = 1 ∧ c * a + d * c = 1 ∧ c * b + d * d = 0
example (h : M07) : False := by
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := h
  apply rational_swap_no_square_root (⟨a, b, c, d⟩ : M2 Int) 1 (by decide)
  change (⟨a * a + b * c, a * b + b * d, c * a + d * c, c * b + d * d⟩ : M2 Int) =
    ⟨0, 1, 1, 0⟩
  rw [h0, h1, h2, h3]

def M08 : Prop := halfStep1 * halfStep1 = scaledSwapG 1
example : ¬ M08 := by unfold M08; decide

def swapMass (p : MassPair) : MassPair :=
  ⟨p.b, p.a, p.nonnegB, p.nonnegA, (Int.add_comm _ _).trans p.total⟩
def concentrated : MassPair := ⟨2, 0, by decide, by decide, rfl⟩

def M09 : Prop := swapMass ∘ dephase ∘ embed = id
example (h : M09) : False := by
  have contra := congrFun h concentrated
  exact (by decide : (0 : Int) ≠ 2) (congrArg MassPair.a contra)

def M10 : Prop :=
  fnSum mu2.elems 2 (fun g => (dconj g (density phasePlus) 0 1).im) =
    4 * (density phasePlus 0 1).im
example : ¬ M10 := by unfold M10; decide

def M11 : Prop := phasePlus = phaseMinus
example (h : M11) : False := phase_lost.2 h

def M12 : Prop := ∃ recover : MassPair → HermitianMass, ∀ q, recover (dephase q) = q
example (h : M12) : False := no_full_recovery_from_retraction dephase (fun _ => rfl) h

def M13 : Prop := IsClassical specker
example (h : M13) : False := specker_no_section ((classical_iff_glues specker).mp h)

def M14 : Prop := ∃ (f : boolModel.H → Unit) (g : Unit → boolModel.H), ∀ x, g (f x) = x
example (h : M14) : False := by
  obtain ⟨f, g, inv⟩ := h
  exact Bool.noConfusion ((inv false).symm.trans (inv true))

def M15 : Prop :=
  ∃ a b : Unit, (fun _ => false) a = (fun _ => true) b
example (h : M15) : False := by
  obtain ⟨_, _, e⟩ := h
  exact Bool.noConfusion e

-- Two contexts with two independent overlap constraints.
def doubleCover : Cover := ⟨Bool, Bool, fun _ => false, fun _ => true⟩
def conflicting : Presheaf doubleCover :=
  ⟨fun _ => boolModel, fun _ => boolModel,
    fun _ => identityMap boolModel,
    fun | false => identityMap boolModel | true => ⟨Bool.not, fun _ => rfl⟩⟩
def M16 : Prop := Nonempty (Section conflicting)
example (h : M16) : False := by
  obtain ⟨⟨s, ok⟩⟩ := h
  have h0 : s false = s true := ok false
  have h1 : s false = Bool.not (s true) := ok true
  exact boolModel.ends.free (s true) (h1.symm.trans h0)

def allIdentity : Presheaf triangle :=
  ⟨fun _ => boolModel, fun _ => boolModel,
    fun _ => identityMap boolModel, fun _ => identityMap boolModel⟩
def M17 : Prop := ¬ Nonempty (Section allIdentity)
example (h : M17) : False := h ⟨⟨fun _ => false, fun _ => rfl⟩⟩

def M18 : Prop := ¬ ∃ a b c d e f g h : Int,
  MargAB a b c d e f g h ∧ MargBC a b c d e f g h ∧ MargCA a b c d e f g h
example (h : M18) : False := h specker_needs_nonneg

-- The left table has zero mass while the right table has one unit in
-- every cell. Removing overlap compatibility would permit these inputs.
def M19 : Prop := ∃ W : Bool → Bool → Bool → Int,
  (∀ a b c, 0 ≤ W a b c) ∧
  (∀ a b, W a b false + W a b true = 0) ∧
  (∀ b c, W false b c + W true b c = 1)
example (h : M19) : False := by
  obtain ⟨W, nonneg, rows, cols⟩ := h
  have h0 := rows false false
  have h1 := rows true false
  have h2 := cols false false
  have h3 := nonneg false false true
  have h4 := nonneg true false true
  omega

end Aleph.Unpointed.QuantumFork.C4Mutants

/-! ## Reflective — Aleph.«0.0.2.5.3.Reflective»
    Namespace: `Aleph.Unpointed.Reflective.C5Mutants` -/
namespace Aleph.Unpointed.Reflective.C5Mutants

def M01 : Prop := ∃ (f : sumModel.H → Unit) (g : Unit → sumModel.H), ∀ x, g (f x) = x
example (h : M01) : False := by
  obtain ⟨f, g, inv⟩ := h
  exact sumModel.ends.free (.inl ()) ((inv (.inr ())).symm.trans (inv (.inl ())))

def M02 : Prop := ¬ IsIso optionModel boolModel
example (h : M02) : False := h inductive_models_pair

def M03 : Prop := ∃ f : PropPair → Unit, ∀ p q, f p = f q → p = q
example (h : M03) : False := by
  obtain ⟨f, injective⟩ := h
  exact Eq.mpr (congrArg Subtype.val (injective propFalse propTrue rfl)) True.intro

def M04 : Prop := ∃ f : PropPair → Bool,
  (∀ p q, f p = f q) ∧ f propFalse = false ∧ f propTrue = true
example (h : M04) : False := by
  obtain ⟨f, constant, ff, ft⟩ := h
  exact Bool.noConfusion (ff.symm.trans ((constant propFalse propTrue).trans ft))

def M05 : Prop := ¬ Nonempty (VerdictOf true)
example (h : M05) : False := h ⟨accepted⟩

def M06 : Prop :=
  OmegaCodex.Computation.ReachCertificate.checkWord accepted.val =
    OmegaCodex.Computation.ReachCertificate.checkWord refused.val
example (h : M06) : False := checker_distinguishes_inputs h

end Aleph.Unpointed.Reflective.C5Mutants

/-! ## Rebuild — Aleph.«0.0.2.5.5.Rebuild»
    Namespace: `Aleph.Unpointed.Rebuild.C6Mutants` -/
namespace Aleph.Unpointed.Rebuild.C6Mutants

open Aleph.PointedRelations (PtdRel Initial Irrefl d2 loop)
open WitnessedDifference.Beginning (Forced beginningBill HasThird)
open Aleph.Yardstick (localBill)

def M01 : Prop := orient boolModel true = d2
example (h : M01) : False := by
  have e := congrArg (fun p : PtdRel => (⟨p.X, p.a⟩ : Σ X : Type, X)) h
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj e).2 : true = false)

def M02 : Prop := ¬ Initial d2
example (h : M02) : False := h d2_initial_rebuilt

def M03 : Prop := Nonempty (DecidableEq loop.X) → localBill loop
example (h : M03) : False := by
  have hd : DecidableEq loop.X := inferInstanceAs (DecidableEq Unit)
  obtain ⟨f, ha, hb, _, _⟩ := h ⟨hd⟩
  exact Bool.noConfusion (ha.symm.trans hb)

def M04 : Prop := ∃ a : boolModel.H, localBill (orient boolModel a) ∧ a = boolModel.ends.swap a
example (h : M04) : False := by
  obtain ⟨a, _, eq⟩ := h
  exact boolModel.ends.free a eq.symm

def M05 : Prop := ∀ p : PtdRel, p.a ≠ p.b
example (h : M05) : False := h loop rfl

def M06 : Prop := Forced beginningBill (fun p => ¬ HasThird p)
example (h : M06) : False := by
  obtain ⟨p, bill, third⟩ := (bill_leaves_open_from_pair boolModel).2
  exact h p bill third

def M07 : Prop := ∃ e : boolModel.H → Unit, ∀ x y, e x = e y → x = y
example (h : M07) : False := by
  obtain ⟨_, injective⟩ := h
  exact Bool.noConfusion (injective false true rfl)

def M08 : Prop := ∀ X : Type, (∃ e : Unit → X, ∀ x y, e x = e y → x = y) →
    ∃ r : X → X → Prop, Irrefl r ∧ ∃ a b, r a b
example (h : M08) : False := by
  obtain ⟨r, noLoop, a, b, holds⟩ := h Unit ⟨id, fun _ _ eq => eq⟩
  exact noLoop () holds

end Aleph.Unpointed.Rebuild.C6Mutants

/-! ## Review set (cross-cutting) — ApartnessFibres, ContextualModels, HalfExchangeExtension, OrientationPrice
    Namespace: `Aleph.Unpointed.ReviewMutants` -/
namespace Aleph.Unpointed.ReviewMutants

open Aleph.Unpointed.Presentations
open Aleph.Unpointed.ApartFirst
open Aleph.Unpointed.LocalDifference
open Aleph.Unpointed.QuantumFork
open Aleph.Unpointed.Reflective
open Aleph.PointedRelations (D2 loop)
open WitnessedDifference.ChshRepairFloor (prBox)
open OmegaCodex.Computation.ReachCertificate (encodeInput swapRules)

def M01 : Prop := ∀ x y : Bool, y = boolModel.ends.swap x ↔ D2 x y
example (h : M01) : False := Bool.noConfusion ((h true false).mp rfl).1

def M02 : Prop := (∀ x : Bool × Bool, fourCycle x ≠ x) → ∀ x, fourCycle (fourCycle x) = x
example (h : M02) : False := Bool.noConfusion (congrArg Prod.fst (h (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide) (false, false)))

def M03 : Prop := occurrenceAt boolModel.ends false ≠ occurrenceAt boolModel.ends true
example (h : M03) : False := h (occurrence_independent boolModel.ends false true)

def M04 : Prop :=
  (partnerOf (occurrenceAt (X := Bool) boolModel.ends false)).swap false = false
example (h : M04) : False := by
  have recovered := (@occurrence_roundtrips Bool inferInstance
    (occurrenceAt boolModel.ends false) boolModel.ends false).2
  unfold M04 at h
  rw [recovered] at h
  exact boolModel.ends.free false h

def M05 : Prop := ∃ m : Map boolModel boolModel, m.f false = m.f true
example (h : M05) : False := by
  obtain ⟨m, equal⟩ := h
  exact boolModel.ends.free (m.f false) ((m.commutes false).symm.trans equal.symm)

def M06 : Prop := Tight nonTightPair
example (h : M06) : False := cotransitive_pair_can_fail_tightness.2 h

def M07 : Prop :=
  ∀ x y a b : Bool, prBox (outcomeIndex x y a b) = 1 ↔ b = a
example (h : M07) : False :=
  Bool.noConfusion ((h true true false true).mp ((pr_table_support true true false true).mpr rfl))

def M08 : Prop :=
  prBox (outcomeIndex true true false false) + prBox (outcomeIndex true true false true) = 2
example (h : M08) : False := by
  have actual := (pr_table_matching_overlap true true false false).1
  exact (by decide : (1 : Int) ≠ 2) (actual.symm.trans h)

def M09 : Prop := Nonempty (Section prSupport)
example (h : M09) : False := pr_no_section h

def M10 : Prop := ¬ Nonempty (Section untwistedTriangle)
example (h : M10) : False := h triangle_can_glue

def M11 : Prop := ∃ r : boolModel.H → boolModel.H, ∀ x, r (r x) = boolModel.ends.swap x
example (h : M11) : False := no_internal_half_exchange boolModel h

def M12 : Prop := ∃ f : Bool → PropPair, f false = f true ∧ f false = propFalse ∧ f true = propTrue
example (h : M12) : False := by
  obtain ⟨_, e, f0, f1⟩ := h
  exact Eq.mpr (congrArg Subtype.val (f0.symm.trans (e.trans f1))) True.intro

def M13 : Prop := ∃ (f : VerdictImage → Unit) (g : Unit → VerdictImage), ∀ v, g (f v) = v
example (h : M13) : False := by
  obtain ⟨_, _, inverse⟩ := h
  have e := (inverse (witnessedVerdict false)).symm.trans (inverse (witnessedVerdict true))
  exact Bool.noConfusion (congrArg Subtype.val e)

def M14 : Prop := ∃ w : List Nat, (fun _ : List Nat => witnessedVerdict false) w = witnessedVerdict true
example (h : M14) : False := by
  obtain ⟨_, e⟩ := h
  exact Bool.noConfusion (congrArg Subtype.val e)

def M15 : Prop :=
  imageOf (encodeInput swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)]) = witnessedVerdict true
example (h : M15) : False := by
  obtain ⟨_, _, _, negative, rfl⟩ := checker_encoded_verdicts
  exact Bool.noConfusion (congrArg Subtype.val (negative.symm.trans h))

def M16 : Prop := Aleph.Yardstick.localBill loop
example (h : M16) : False := by
  obtain ⟨_, ha, hb, _⟩ := h
  exact Bool.noConfusion (ha.symm.trans hb)

def M17 : Prop := ∃ r : HermitianMass → MassPair,
  (∀ c, r (embed c) = c) ∧
    ∀ p q, r p = r q → p.coherence.im = q.coherence.im
example (h : M17) : False := by
  obtain ⟨r, retract, keep⟩ := h
  obtain ⟨p, q, sameImage, different⟩ := retraction_loses_imaginary_coherence r retract
  exact different (keep p q sameImage)

def M18 : Prop :=
  ∀ x y : Bool,
    if x then (prNext x y).1 = x else (prNext x y).2 = y
example (h : M18) : False := Bool.noConfusion (h false false)

end Aleph.Unpointed.ReviewMutants

section AxiomReport
open Aleph.Yardstick.Mutants
#print axioms refutesM01
#print axioms refutesM02
#print axioms refutesM03
#print axioms refutesM04
#print axioms refutesM05
#print axioms refutesM06
#print axioms refutesM07
#print axioms refutesM08
#print axioms refutesM09
#print axioms refutesM10
#print axioms refutesM11
#print axioms refutesM12
#print axioms refutesM13
#print axioms refutesM14
#print axioms refutesM15
end AxiomReport
