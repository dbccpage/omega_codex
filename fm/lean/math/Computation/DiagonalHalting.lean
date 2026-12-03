import Computation.Rewriting
import WitnessedDifference.DiagonalFlip

/-!
# Diagonal halting obstruction, class-relative transport, and the rewriting bridge

Core-only reconstruction of TFQM (revision `fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`):
`lean4/GenesisCompUniv.lean` (`halting_not_computable`, `reach_irreducible_iff`,
`reach_irreducible_not_computable`, `NFReach`, `nfReach_iff`, `nfReach_not_computable`,
`reach_problem_not_computable`), `lean4/AuthIncompleteness/GlobalLift.lean` (`Decides`,
`NoTotalDecider`, `ValidityReduction`, `ClosedUnderReduction`,
`total_authorizer_yields_source_decider`, `no_source_decider_blocks_total_authorizer`) and
`lean4/AuthIncompleteness/MathlibBridge.lean` (`halting_has_no_computable_decider`,
`computable_closed_under_computable_reduction`,
`no_computable_authorizer_of_computable_reduction`); atlas
`atlas/090_computation_complexity_pvnp/computation_proofs.md` sections 1.7, 1.8 and 3.1.

Layer: structural obstruction. CONDITIONAL result: no theorem here says that any concrete
machine model has an undecidable halting problem. Every statement is relative to a declared
program system and a declared class of allowed Boolean deciders.

What is stated.
* `ProgramSystem`: codes, inputs, a halting predicate `halts : Code → Input → Prop` and a coding
  `quote : Code → Input` of codes as inputs. `SelfHalts S e` is `S.halts e (S.quote e)`.
* The diagonal premise is `Realises S allowed`: every allowed predicate `g` on codes is a row,
  that is the halting set `c ↦ S.halts e (S.quote c)` of some code `e` (rows in the sense of
  DER-108). With it, a closure of the class under the flipped diagonal or under negation.
* Headline, two-argument form (`pair_halting_no_allowed_decider`): under `Realises` and closure
  of the class under the flipped diagonal `diagFlip (fun b => !b)` of allowed pair deciders, no
  allowed pair decider is correct even only on quoted codes (`QuotedDecides`). Only this form is
  derived from the imported generic diagonal `WitnessedDifference.DiagonalFlip.diagFlip_ne_row`
  (DER-108); the self form below uses its own two-line diagonal.
* Headline, self form (`self_halting_no_allowed_decider`): under `Realises` and closure of the
  class under Boolean negation, no allowed decider decides `SelfHalts S`.
* Each premise is needed. `Realises`: `unitSystem` (one code, always halting) with the full
  class meets both closures, fails `Realises` and has deciders of both forms, stated together in
  `unit_full_countermodel` (parts `unit_full_not_realises`, `unit_system_decided`,
  `unit_system_pair_decided`; `unit_system_not_realises` is the one-element-class variant). The
  closures: `rowSystem` (halting depends only on the input, class `{id}` and pair class
  `{fun _ c => c}`) meets `Realises`, fails negation closure and diagonal closure, and has allowed
  deciders of both forms, stated per form in `row_system_self_countermodel` and
  `row_system_pair_countermodel`.
* Nonvacuity and class-relativity: `boolSystem` with the constant deciders meets `Realises` and
  negation closure (`bool_system_realises`, `bool_system_neg_closed`), so no constant decider
  decides its self-halting (`bool_system_no_const_decider`), while `fun e => !e`, outside the
  class, does (`bool_system_decided_outside_class`).
* Pointwise lemma, disclosed as such: `PointwiseDiagonal S allowed` (every allowed `d` has a code
  `e` with `SelfHalts S e ↔ d e = false`) is, pointwise, the statement that `d` does not decide
  `SelfHalts S`; it is classically EQUIVALENT to the conclusion `NoTotalDecider allowed
  (SelfHalts S)` (the converse direction needs excluded middle and is not stated here). It is
  therefore not an admission of this module; it is the intermediate step
  `pointwise_diagonal_of_realises` (from `Realises` and negation closure) followed by
  `no_decider_of_pointwise_diagonal`.
* Class-relative transport (AUTHF, restated): `total_decider_pullback` and
  `no_decider_transport`: if `h x ↔ valid (m x)` and allowed validity deciders precompose with `m`
  to allowed source deciders, no allowed source decider gives no allowed validity decider.
  Fixtures: `transport_needs_closure_fixture` (empty source class, full target class: closure
  fails and validity is decided) and `transport_needs_iff_fixture` (constant deciders on both
  sides, closure holds, the iff fails and validity is decided).
  `pair_halting_no_allowed_decider_of_self`: the transport along `e ↦ (e, quote e)`.
* Rewriting bridge, over `Computation.Rewriting` (`Reach`, `Irreducible`, imported):
  `NFReach R w` is `∃ w', Reach R w w' ∧ Irreducible R w'`. `nfReach_no_allowed_decider` is the
  transport theorem `no_decider_transport` applied with `valid := NFReach R` and `m := s`; it uses
  nothing specific about `Reach` or `Irreducible` beyond the simulation iff
  `hp x ↔ NFReach R (s x)` (the C05 simulation shape, taken as hypothesis) and holds verbatim for
  any predicate on words in place of `NFReach R`. `nfReach_undecidable_of_fixed_interpreter`
  combines it with the self-form headline under the named owed admission
  `fixed_interpreter_in_rewriting_model`. Fixtures: with no rules normal-form reach is decided by
  `fun _ => true` (`empty_rules_nfReach_decided`); a toy instance (`boolSystem`, constant
  deciders, one looping rule over `Unit` marks, a two-word start map) meets the owed admission
  (`bool_fixed_interpreter_fixture`), so normal-form reach of that rule has no constant decider,
  while `fun w => w.isEmpty` decides it (`loop_rules_nfReach_decided_outside_class`). Two parts
  of the owed admission are shown needed for its conclusion: `o05_start_closure_needed` (full word
  class: the other three parts hold, start-map closure fails, `isEmpty` decides) and
  `o05_sim_needed` (no rules: the other three parts hold, the simulation iff fails, the constant
  `true` in the class decides). The parts `Realises` and negation closure are covered by the
  headline countermodels.
* Composition with C05, NOT stated here: the module does not import C05. C05's `halts_iff`
  supplies `Halts M c ↔ NFReach (Rules M) w` for a representing word `w`, so with
  `SelfHalts S e ↔ Halts M (init e)` and the start map `cfgWord ∘ init`, the simulation part of
  the owed admission holds for `Rules M`; that one-line composition is left to integration.
  Universe levels: `NFReach`, the bridge and the transport are universe-polymorphic in the mark
  and carrier types (`Type u`), so C05's polymorphic tapes fit; `ProgramSystem` itself has
  `Code Input : Type` (level 0).

Admissions, by name.
* `S0_lean_core_host`.
* `Realises` with negation closure (self form) or with flipped-diagonal closure (two-argument
  form): hypotheses of the headline theorems.
* `fixed_interpreter_in_rewriting_model` (OWED, plan item O05): a program system over the
  rewriting model, that is rules `R` over a mark type and a start-word map `s : Code → List α`,
  meeting `Realises` for the allowed class, closure of that class under negation, the simulation
  iff `SelfHalts S e ↔ NFReach R (s e)` for every code, and closure under the start map (every
  allowed word decider `a` gives the allowed code decider `a ∘ s`). It contains no
  undecidability statement; undecidability is derived from it. TFQM obtains the analogue from
  Mathlib's `Nat.Partrec.Code` (Kleene's evaluator code), the `PartrecToTM2`, `TM2to1`, `TM1to0`
  compilers and `ComputablePred.halting_problem`, all imported from Mathlib there; none of that
  is available core-only and it is owed here. The start-map closure part corresponds to the
  legacy OPEN lemma `startWord_computable`.

Differences from the legacy statement and why. The legacy fixes the class to Mathlib's
`Computable` and the system to `Nat.Partrec.Code`, and discharges the diagonal through
`ComputablePred.halting_problem` (Mathlib, which uses `Classical.choice`). The legacy fixes an
input `n` and varies the code (`fun c => (eval c n).Dom`); here the self form is self-application
on `quote e` and the two-argument form ranges over quoted codes. Here the system and the class
are abstract and the diagonal content is the explicit premise `Realises` plus a closure. The
legacy `computable_closed_under_computable_reduction` (closure discharged from computability of
the map) is not carried: closure is the hypothesis `hclos`. The legacy's `reach_irreducible_iff`
is a theorem about the composite TM0 machine; here the simulation iff is a hypothesis (supplied
by C05 for TM0 machines, not by this module). The legacy finite-marks statements
(`used_marks_finite`, `card_G1`) and the TM2 output form are not carried: they are facts about
Mathlib's compiled machine. No lower bound or minimum is claimed. Nothing here settles P vs NP
or any open problem.
-/

namespace OmegaCodex.Computation.DiagonalHalting

open OmegaCodex.Computation.Rewriting
open WitnessedDifference.DiagonalFlip

universe u v

/-! ## Deciders and classes (restated from GlobalLift) -/

/-- `d` decides `P`: `d x = true ↔ P x` for every `x`. -/
def Decides {X : Type u} (P : X → Prop) (d : X → Bool) : Prop :=
  ∀ x, d x = true ↔ P x

/-- No decider in the declared class decides `P` (class-relative). -/
def NoTotalDecider {X : Type u} (allowed : (X → Bool) → Prop) (P : X → Prop) : Prop :=
  ¬ ∃ d, allowed d ∧ Decides P d

/-! ## Program systems and the diagonal premise -/

/-- An abstract program system: codes, inputs, a halting predicate and a coding of codes as
inputs. -/
structure ProgramSystem where
  Code : Type
  Input : Type
  halts : Code → Input → Prop
  quote : Code → Input

/-- A code halts on its own quoted code. -/
def SelfHalts (S : ProgramSystem) (e : S.Code) : Prop := S.halts e (S.quote e)

/-- The diagonal premise: every allowed predicate on codes is the halting set of some code on
quoted codes (a row). -/
def Realises (S : ProgramSystem) (allowed : (S.Code → Bool) → Prop) : Prop :=
  ∀ g, allowed g → ∃ e, ∀ c, S.halts e (S.quote c) ↔ g c = true

/-- `D` decides two-argument halting on quoted codes (no condition on other inputs). -/
def QuotedDecides (S : ProgramSystem) (D : S.Code → S.Input → Bool) : Prop :=
  ∀ e c, D e (S.quote c) = true ↔ S.halts e (S.quote c)

/-- Headline, two-argument form, from the imported generic diagonal `diagFlip_ne_row`
(DER-108): if every allowed predicate is realised, and the flipped diagonal of every allowed
pair decider is allowed, no allowed pair decider is correct even only on quoted codes. -/
theorem pair_halting_no_allowed_decider (S : ProgramSystem)
    (allowed : (S.Code → Bool) → Prop) (allowedPair : (S.Code → S.Input → Bool) → Prop)
    (hreal : Realises S allowed)
    (hdiag : ∀ D, allowedPair D →
      allowed (diagFlip (fun b => !b) (fun e c => D e (S.quote c)))) :
    ¬ ∃ D, allowedPair D ∧ QuotedDecides S D := by
  rintro ⟨D, hD, hdec⟩
  let F : S.Code → S.Code → Bool := fun e c => D e (S.quote c)
  obtain ⟨e0, he0⟩ := hreal _ (hdiag D hD)
  apply diagFlip_ne_row (fun b => !b) not_fixed_point_free F e0
  funext c
  exact Bool.eq_iff_iff.mpr ((hdec e0 c).trans (he0 c))

/-- Pointwise diagonal. NOTE: this is, pointwise, "no allowed `d` decides `SelfHalts S`", and
is classically equivalent to `NoTotalDecider allowed (SelfHalts S)`; it is an intermediate
lemma, not an admission. -/
def PointwiseDiagonal (S : ProgramSystem) (allowed : (S.Code → Bool) → Prop) : Prop :=
  ∀ d, allowed d → ∃ e, (S.halts e (S.quote e) ↔ d e = false)

/-- `Realises` and closure under negation give the pointwise diagonal. -/
theorem pointwise_diagonal_of_realises (S : ProgramSystem) (allowed : (S.Code → Bool) → Prop)
    (hreal : Realises S allowed) (hneg : ∀ d, allowed d → allowed (fun c => !(d c))) :
    PointwiseDiagonal S allowed := by
  intro d hd
  obtain ⟨e, he⟩ := hreal _ (hneg d hd)
  refine ⟨e, (he e).trans ?_⟩
  cases d e <;> decide

/-- The constructive half of the equivalence of `PointwiseDiagonal` with the conclusion. -/
theorem no_decider_of_pointwise_diagonal (S : ProgramSystem) (allowed : (S.Code → Bool) → Prop)
    (hpw : PointwiseDiagonal S allowed) : NoTotalDecider allowed (SelfHalts S) := by
  rintro ⟨d, hd, hdec⟩
  obtain ⟨e, he⟩ := hpw d hd
  cases hde : d e with
  | false =>
    have ht : d e = true := (hdec e).mpr (he.mpr hde)
    rw [hde] at ht
    exact Bool.noConfusion ht
  | true =>
    have hf : d e = false := he.mp ((hdec e).mp hde)
    rw [hde] at hf
    exact Bool.noConfusion hf

/-- Headline, self form: under `Realises` and closure under negation no allowed decider decides
self-halting. -/
theorem self_halting_no_allowed_decider (S : ProgramSystem) (allowed : (S.Code → Bool) → Prop)
    (hreal : Realises S allowed) (hneg : ∀ d, allowed d → allowed (fun c => !(d c))) :
    NoTotalDecider allowed (SelfHalts S) :=
  no_decider_of_pointwise_diagonal S allowed (pointwise_diagonal_of_realises S allowed hreal hneg)

/-! ## Each premise is needed -/

/-- One code, one input, always halting. -/
def unitSystem : ProgramSystem where
  Code := Unit
  Input := Unit
  halts := fun _ _ => True
  quote := fun _ => ()

/-- `unitSystem` with every decider allowed: `fun _ => true` decides self-halting (negation
closure holds trivially for the full class). -/
theorem unit_system_decided :
    ¬ NoTotalDecider (fun _ : unitSystem.Code → Bool => True) (SelfHalts unitSystem) :=
  fun h => h ⟨fun _ => true, trivial, fun _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

/-- `unitSystem` with every decider allowed has a pair decider (diagonal closure holds
trivially). -/
theorem unit_system_pair_decided :
    ∃ D, (fun _ : unitSystem.Code → unitSystem.Input → Bool => True) D ∧ QuotedDecides unitSystem D :=
  ⟨fun _ _ => true, trivial, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

/-- `unitSystem` fails `Realises`, even for the one-element class `{fun _ => false}`; so
`Realises` cannot be dropped from either headline. -/
theorem unit_system_not_realises :
    ¬ Realises unitSystem (fun g => g = fun _ => false) := by
  intro h
  obtain ⟨e, he⟩ := h (fun _ => false) rfl
  exact Bool.noConfusion ((he ()).mp trivial)

/-- `unitSystem` fails `Realises` for the full class. -/
theorem unit_full_not_realises : ¬ Realises unitSystem (fun _ => True) := by
  intro h
  obtain ⟨e, he⟩ := h (fun _ => false) trivial
  exact Bool.noConfusion ((he ()).mp trivial)

/-- `unitSystem` with the full class, bundled: both closures hold, `Realises` fails, and
deciders of both forms exist. -/
theorem unit_full_countermodel :
    (∀ d : unitSystem.Code → Bool, (fun _ => True) d → (fun _ => True) (fun c => !(d c))) ∧
    (∀ D : unitSystem.Code → unitSystem.Input → Bool, (fun _ => True) D →
      (fun _ : unitSystem.Code → Bool => True)
        (diagFlip (fun b => !b) (fun e c => D e (unitSystem.quote c)))) ∧
    ¬ Realises unitSystem (fun _ => True) ∧
    ¬ NoTotalDecider (fun _ : unitSystem.Code → Bool => True) (SelfHalts unitSystem) ∧
    (∃ D, (fun _ : unitSystem.Code → unitSystem.Input → Bool => True) D ∧
      QuotedDecides unitSystem D) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, unit_full_not_realises, unit_system_decided,
    unit_system_pair_decided⟩

/-- Codes and inputs `Bool`, quoting the identity, and every code halts exactly on `true`. -/
def rowSystem : ProgramSystem where
  Code := Bool
  Input := Bool
  halts := fun _ x => x = true
  quote := fun e => e

/-- `rowSystem` meets `Realises` for the class `{id}`. -/
theorem row_system_realises : Realises rowSystem (fun g => g = fun c => c) := by
  rintro g rfl
  exact ⟨true, fun _ => Iff.rfl⟩

/-- The class `{id}` is not closed under negation. -/
theorem row_system_not_neg_closed :
    ¬ ∀ d : Bool → Bool, d = (fun c => c) → (fun c => !(d c)) = fun c => c := by
  intro h
  exact Bool.noConfusion (congrFun (h (fun c => c) rfl) true)

/-- The identity decides self-halting in `rowSystem`: negation closure cannot be dropped from
the self form (`{id}` meets `Realises` by `row_system_realises`). -/
theorem row_system_decided : Decides (SelfHalts rowSystem) (fun c : Bool => c) :=
  fun _ => Iff.rfl

/-- The flipped diagonal of the pair decider `fun _ c => c` is not in `{id}`. -/
theorem row_system_not_diag_closed :
    ¬ ∀ D : Bool → Bool → Bool, D = (fun _ c => c) →
      diagFlip (fun b => !b) (fun e c => D e (rowSystem.quote c)) = fun c => c := by
  intro h
  exact Bool.noConfusion (congrFun (h (fun _ c => c) rfl) true)

/-- `fun _ c => c` decides halting in `rowSystem`: diagonal closure cannot be dropped from the
two-argument form. -/
theorem row_system_pair_decided : QuotedDecides rowSystem (fun _ c => c) :=
  fun _ _ => Iff.rfl

/-- `rowSystem`, self form, bundled: `Realises` for `{id}`, negation closure fails, `id`
(allowed) decides self-halting. -/
theorem row_system_self_countermodel :
    Realises rowSystem (fun g => g = fun c => c) ∧
    (¬ ∀ d : Bool → Bool, d = (fun c => c) → (fun c => !(d c)) = fun c => c) ∧
    ¬ NoTotalDecider (fun g : Bool → Bool => g = fun c => c) (SelfHalts rowSystem) :=
  ⟨row_system_realises, row_system_not_neg_closed,
    fun h => h ⟨fun c => c, rfl, row_system_decided⟩⟩

/-- `rowSystem`, pair form, bundled: `Realises` for `{id}`, diagonal closure fails for the pair
class `{fun _ c => c}`, whose member is correct on quoted codes. -/
theorem row_system_pair_countermodel :
    Realises rowSystem (fun g => g = fun c => c) ∧
    (¬ ∀ D : Bool → Bool → Bool, D = (fun _ c => c) →
      diagFlip (fun b => !b) (fun e c => D e (rowSystem.quote c)) = fun c => c) ∧
    ∃ D : Bool → Bool → Bool, D = (fun _ c => c) ∧ QuotedDecides rowSystem D :=
  ⟨row_system_realises, row_system_not_diag_closed, ⟨_, rfl, row_system_pair_decided⟩⟩

/-! ## Nonvacuity and class-relativity -/

/-- Codes `Bool`, quoting the identity, code `e` halts on `x` iff `e = false`. -/
def boolSystem : ProgramSystem where
  Code := Bool
  Input := Bool
  halts := fun e _ => e = false
  quote := fun e => e

/-- The constant deciders. -/
def ConstClass {X : Type u} (d : X → Bool) : Prop := ∃ b : Bool, d = fun _ => b

theorem bool_system_realises : Realises boolSystem ConstClass := by
  rintro g ⟨b, rfl⟩
  cases b with
  | true => exact ⟨false, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | false =>
    exact ⟨true, fun _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩⟩

theorem bool_system_neg_closed : ∀ d : Bool → Bool, ConstClass d → ConstClass (fun c => !(d c)) := by
  rintro d ⟨b, rfl⟩
  exact ⟨!b, rfl⟩

/-- Hence no constant decider decides self-halting in `boolSystem`. -/
theorem bool_system_no_const_decider : NoTotalDecider ConstClass (SelfHalts boolSystem) :=
  self_halting_no_allowed_decider boolSystem ConstClass bool_system_realises bool_system_neg_closed

/-- Yet `fun e => !e`, outside the class, decides it: the obstruction is class-relative. -/
theorem bool_system_decided_outside_class :
    Decides (SelfHalts boolSystem) (fun e : Bool => !e) ∧ ¬ ConstClass (fun e : Bool => !e) := by
  refine ⟨fun e => ?_, ?_⟩
  · cases e with
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · rintro ⟨b, hb⟩
    have h0 := congrFun hb false
    have h1 := congrFun hb true
    simp only [Bool.not_false, Bool.not_true] at h0 h1
    rw [← h0] at h1
    exact Bool.noConfusion h1

/-! ## Class-relative transport (AUTHF, restated) -/

/-- An allowed validity decider pulls back along `m` to an allowed source decider. -/
theorem total_decider_pullback {H : Type u} {X : Type v} (h : H → Prop) (valid : X → Prop) (m : H → X)
    (hm : ∀ x, h x ↔ valid (m x))
    (allowedH : (H → Bool) → Prop) (allowedX : (X → Bool) → Prop)
    (hclos : ∀ a, allowedX a → allowedH (fun x => a (m x)))
    (a : X → Bool) (ha : allowedX a) (hdec : Decides valid a) :
    allowedH (fun x => a (m x)) ∧ Decides h (fun x => a (m x)) :=
  ⟨hclos a ha, fun x => (hdec (m x)).trans (hm x).symm⟩

/-- Transport: no allowed source decider gives no allowed validity decider. -/
theorem no_decider_transport {H : Type u} {X : Type v} (h : H → Prop) (valid : X → Prop) (m : H → X)
    (hm : ∀ x, h x ↔ valid (m x))
    (allowedH : (H → Bool) → Prop) (allowedX : (X → Bool) → Prop)
    (hclos : ∀ a, allowedX a → allowedH (fun x => a (m x)))
    (hno : NoTotalDecider allowedH h) : NoTotalDecider allowedX valid := by
  rintro ⟨a, ha, hdec⟩
  exact hno ⟨_, total_decider_pullback h valid m hm allowedH allowedX hclos a ha hdec⟩

/-- Closure is needed: empty source class (so the source has no allowed decider), full target
class, identity map and iff; closure fails and validity is decided. -/
theorem transport_needs_closure_fixture :
    NoTotalDecider (fun _ : Unit → Bool => False) (fun _ : Unit => True) ∧
    ¬ (∀ a : Unit → Bool, (fun _ => True) a → (fun _ : Unit → Bool => False) (fun x => a (id x))) ∧
    ¬ NoTotalDecider (fun _ : Unit → Bool => True) (fun _ : Unit => True) := by
  refine ⟨fun ⟨_, hf, _⟩ => hf, fun hc => hc (fun _ => true) trivial, fun hn => ?_⟩
  exact hn ⟨fun _ => true, trivial, fun _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

/-- The iff is needed: constant deciders on both sides and the identity map (closure holds);
`b = true` has no constant decider, `True` is decided by a constant. -/
theorem transport_needs_iff_fixture :
    (∀ a : Bool → Bool, ConstClass a → ConstClass (fun x => a (id x))) ∧
    NoTotalDecider ConstClass (fun b : Bool => b = true) ∧
    ¬ NoTotalDecider ConstClass (fun _ : Bool => True) := by
  refine ⟨fun a ha => ha, ?_, fun hn => ?_⟩
  · rintro ⟨d, ⟨c, rfl⟩, hdec⟩
    cases c with
    | true => exact Bool.noConfusion ((hdec false).mp rfl)
    | false => exact Bool.noConfusion ((hdec true).mpr rfl)
  · exact hn ⟨fun _ => true, ⟨true, rfl⟩, fun _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

/-- Transport along `e ↦ (e, quote e)`: under `Realises` and negation closure, no allowed
uncurried pair decider (closed under that precomposition) decides two-argument halting. -/
theorem pair_halting_no_allowed_decider_of_self (S : ProgramSystem)
    (allowed : (S.Code → Bool) → Prop) (allowedPair : (S.Code × S.Input → Bool) → Prop)
    (hreal : Realises S allowed) (hneg : ∀ d, allowed d → allowed (fun c => !(d c)))
    (hclos : ∀ a, allowedPair a → allowed (fun e => a (e, S.quote e))) :
    NoTotalDecider allowedPair (fun p : S.Code × S.Input => S.halts p.1 p.2) :=
  no_decider_transport (SelfHalts S) (fun p : S.Code × S.Input => S.halts p.1 p.2)
    (fun e => (e, S.quote e)) (fun _ => Iff.rfl) allowed allowedPair hclos
    (self_halting_no_allowed_decider S allowed hreal hneg)

/-! ## The rewriting bridge (the transport theorem applied to `NFReach`) -/

/-- Normal-form reach: some irreducible word is reachable from `w`. -/
def NFReach {α : Type u} (R : List α → List α → Prop) (w : List α) : Prop :=
  ∃ w', Reach R w w' ∧ Irreducible R w'

/-- `no_decider_transport` with `valid := NFReach R` and `m := s`. Nothing about `Reach` or
`Irreducible` is used beyond the simulation iff `hsim`. -/
theorem nfReach_no_allowed_decider {I : Type v} {α : Type u} (hp : I → Prop)
    (R : List α → List α → Prop) (s : I → List α) (hsim : ∀ x, hp x ↔ NFReach R (s x))
    (allowedI : (I → Bool) → Prop) (allowedW : (List α → Bool) → Prop)
    (hclos : ∀ a, allowedW a → allowedI (fun x => a (s x)))
    (hno : NoTotalDecider allowedI hp) : NoTotalDecider allowedW (NFReach R) :=
  no_decider_transport hp (NFReach R) s hsim allowedI allowedW hclos hno

/-- OWED admission (O05): a program system over the rewriting model (rules `R`, start words
`s`) meeting `Realises`, negation closure, the simulation iff and closure under the start map.
It states no undecidability. TFQM obtains its analogue from Mathlib's `Nat.Partrec.Code` and
the TM2 to TM1 to TM0 compilers; it is owed here. -/
def fixed_interpreter_in_rewriting_model (S : ProgramSystem) (allowed : (S.Code → Bool) → Prop)
    {α : Type u} (R : List α → List α → Prop) (s : S.Code → List α)
    (allowedW : (List α → Bool) → Prop) : Prop :=
  Realises S allowed ∧ (∀ d, allowed d → allowed (fun c => !(d c))) ∧
    (∀ e, SelfHalts S e ↔ NFReach R (s e)) ∧ (∀ a, allowedW a → allowed (fun e => a (s e)))

/-- Conditional on `fixed_interpreter_in_rewriting_model`, normal-form reach of `R` has no
allowed decider. -/
theorem nfReach_undecidable_of_fixed_interpreter (S : ProgramSystem)
    (allowed : (S.Code → Bool) → Prop) {α : Type u} (R : List α → List α → Prop)
    (s : S.Code → List α) (allowedW : (List α → Bool) → Prop)
    (hfi : fixed_interpreter_in_rewriting_model S allowed R s allowedW) :
    NoTotalDecider allowedW (NFReach R) :=
  nfReach_no_allowed_decider (SelfHalts S) R s hfi.2.2.1 allowed allowedW hfi.2.2.2
    (self_halting_no_allowed_decider S allowed hfi.1 hfi.2.1)

/-- With no rules every word is irreducible and `fun _ => true` decides normal-form reach. -/
theorem empty_rules_nfReach_decided {α : Type u} :
    Decides (NFReach (fun _ _ : List α => False)) (fun _ => true) := by
  intro w
  refine ⟨fun _ => ⟨w, Reach.refl w, ?_⟩, fun _ => rfl⟩
  rintro w' ⟨_, _, _, _, hR, _, _⟩
  exact hR

/-- One looping rule `[()] → [()]` over `Unit` marks. -/
def loopRules (l r : List Unit) : Prop := l = [()] ∧ r = [()]

theorem loop_nonempty_reducible (w : List Unit) (hw : w ≠ []) : ¬ Irreducible loopRules w := by
  intro hirr
  cases w with
  | nil => exact hw rfl
  | cons a t => exact hirr ([()] ++ t) ⟨[], t, [()], [()], ⟨rfl, rfl⟩, by cases a; rfl, rfl⟩

theorem loop_reach_nonempty {w w' : List Unit} (h : Reach loopRules w w') (hw : w ≠ []) :
    w' ≠ [] := by
  induction h with
  | refl => exact hw
  | tail _ hs _ =>
    obtain ⟨u, v, l, r, ⟨_, hr⟩, _, rfl⟩ := hs
    subst hr
    intro he
    have := congrArg List.length he
    simp at this

theorem loop_nfReach_iff (w : List Unit) : NFReach loopRules w ↔ w = [] := by
  constructor
  · rintro ⟨w', hr, hirr⟩
    cases w with
    | nil => rfl
    | cons a t =>
      exact absurd hirr (loop_nonempty_reducible w' (loop_reach_nonempty hr (List.cons_ne_nil a t)))
  · rintro rfl
    refine ⟨[], Reach.refl [], ?_⟩
    rintro w' ⟨u, v, l, r, ⟨rfl, _⟩, he, _⟩
    have := congrArg List.length he
    simp at this

/-- Start words for `boolSystem`: the halting code `false` starts at the irreducible empty word,
the code `true` at `[()]`, which only loops. -/
def boolStart (e : Bool) : List Unit := if e then [()] else []

/-- Toy instance of the owed admission: `boolSystem`, constant deciders, `loopRules`,
`boolStart`, constant word deciders. -/
theorem bool_fixed_interpreter_fixture :
    fixed_interpreter_in_rewriting_model boolSystem ConstClass loopRules boolStart ConstClass := by
  refine ⟨bool_system_realises, bool_system_neg_closed, fun e => ?_, ?_⟩
  · rw [loop_nfReach_iff]
    cases e with
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | true => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (List.cons_ne_nil _ _)⟩
  · rintro a ⟨b, rfl⟩
    exact ⟨b, rfl⟩

/-- So normal-form reach of `loopRules` has no constant decider, while `fun w => w.isEmpty`,
outside the class, decides it. -/
theorem loop_rules_nfReach_decided_outside_class :
    NoTotalDecider ConstClass (NFReach loopRules) ∧
    Decides (NFReach loopRules) (fun w => w.isEmpty) := by
  refine ⟨nfReach_undecidable_of_fixed_interpreter boolSystem ConstClass loopRules boolStart
    ConstClass bool_fixed_interpreter_fixture, fun w => ?_⟩
  rw [loop_nfReach_iff]
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a t => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (List.cons_ne_nil _ _)⟩

/-- The start-map clause of the owed admission is needed: with the full word class the other
three clauses hold for `boolSystem`, `ConstClass`, `loopRules`, `boolStart`, start-map closure
fails, and `fun w => w.isEmpty` decides normal-form reach. -/
theorem o05_start_closure_needed :
    Realises boolSystem ConstClass ∧
    (∀ d : Bool → Bool, ConstClass d → ConstClass (fun c => !(d c))) ∧
    (∀ e, SelfHalts boolSystem e ↔ NFReach loopRules (boolStart e)) ∧
    ¬ (∀ a : List Unit → Bool, (fun _ => True) a → ConstClass (fun e => a (boolStart e))) ∧
    ¬ NoTotalDecider (fun _ : List Unit → Bool => True) (NFReach loopRules) := by
  refine ⟨bool_system_realises, bool_system_neg_closed, bool_fixed_interpreter_fixture.2.2.1,
    ?_, ?_⟩
  · intro h
    obtain ⟨b, hb⟩ := h (fun w => w.isEmpty) trivial
    have h0 := congrFun hb false
    have h1 := congrFun hb true
    simp only [boolStart] at h0 h1
    rw [← h0] at h1
    exact Bool.noConfusion h1
  · intro hn
    exact hn ⟨_, trivial, loop_rules_nfReach_decided_outside_class.2⟩

/-- The simulation clause of the owed admission is needed: with no rules the other three
clauses hold for `boolSystem`, `ConstClass`, `boolStart`, the simulation iff fails, and the
constant `true` (in the class) decides normal-form reach. -/
theorem o05_sim_needed :
    Realises boolSystem ConstClass ∧
    (∀ d : Bool → Bool, ConstClass d → ConstClass (fun c => !(d c))) ∧
    (∀ a : List Unit → Bool, ConstClass a → ConstClass (fun e => a (boolStart e))) ∧
    ¬ (∀ e, SelfHalts boolSystem e ↔ NFReach (fun _ _ : List Unit => False) (boolStart e)) ∧
    ¬ NoTotalDecider ConstClass (NFReach (fun _ _ : List Unit => False)) := by
  refine ⟨bool_system_realises, bool_system_neg_closed, ?_, fun h => ?_, fun hn => ?_⟩
  · rintro a ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · exact Bool.noConfusion ((h true).mpr ((empty_rules_nfReach_decided (boolStart true)).mp rfl))
  · exact hn ⟨_, ⟨true, rfl⟩, empty_rules_nfReach_decided⟩

end OmegaCodex.Computation.DiagonalHalting
