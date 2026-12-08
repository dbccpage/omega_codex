import Init
import OmegaEngine.Moscow.Operads.Colours
import OmegaEngine.Moscow.Operads.Planar

/-!
# OP-09 & OP-19: Four-Polarity Core, Graft Guards, Finding Monotonicity, and Detection–Repair Orthogonality

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Formalizes the `OP-19` completion over the binary `(O^+, O^-)` core in `Planar.lean`:
- `Polarity4` (`constructive | interrogative | corrective | gate`) and projection
  `Polarity4.toBinary : Polarity4 → Polarity`
- Three anti-skill grafting sites (`GraftSite = vertex | edge | tree`) and preflight
  `GraftGuard` validation
- Dual-control fixture checks (`DualControlFixture`, Law 6)
- Detection–repair orthogonality (Prime Law 4) separating interrogative `O^-` detectors
  from corrective `O_repair` proposals and non-authoritative `O_gate` decisions
- Finding non-erasure monotonicity across interrogative extensions and repair steps (Prime Law 8)
- Fail-closed `Gate4Receipt` carrying `AuthorityEffect.none` and `AuthorizedBy.none`.
-/

namespace OmegaEngine.Moscow.Operads.Polarized

open OmegaEngine.Moscow.Operads

/-- Full four-polarity operad classification (`OP-19`):
    - `constructive`  (`O^+`): produces candidate artifacts
    - `interrogative` (`O^-`): inspects subjects and emits findings without mutating them
    - `corrective`    (`O_repair`): proposes localized repair candidates
    - `gate`          (`A_gate`): projects checked findings to a non-authoritative disposition. -/
inductive Polarity4 where
  | constructive  : Polarity4
  | interrogative : Polarity4
  | corrective    : Polarity4
  | gate          : Polarity4
  deriving Repr, DecidableEq

def allPolarity4 : List Polarity4 :=
  [.constructive, .interrogative, .corrective, .gate]

theorem allPolarity4_length : allPolarity4.length = 4 := rfl

theorem allPolarity4_nodup : allPolarity4.Nodup := by decide

theorem polarity4_mem_all (p : Polarity4) : p ∈ allPolarity4 := by
  cases p <;> simp [allPolarity4]

/-- Projection from `Polarity4` to the binary `(O^+, O^-)` core (`Polarity`).
    Constructive and corrective operations project to `.plus`;
    interrogative and gate operations project to `.minus`. -/
def Polarity4.toBinary : Polarity4 → Polarity
  | .constructive  => Polarity.plus
  | .interrogative => Polarity.minus
  | .corrective    => Polarity.plus
  | .gate          => Polarity.minus

theorem toBinary_constructive : Polarity4.constructive.toBinary = Polarity.plus := rfl
theorem toBinary_interrogative : Polarity4.interrogative.toBinary = Polarity.minus := rfl
theorem toBinary_corrective : Polarity4.corrective.toBinary = Polarity.plus := rfl
theorem toBinary_gate : Polarity4.gate.toBinary = Polarity.minus := rfl

/-- Prime Law 4 (Polarity separation): detection (`interrogative`), repair (`corrective`),
    production (`constructive`), and gating (`gate`) are pairwise distinct polarities. -/
theorem polarity4_detection_repair_orthogonal :
    Polarity4.interrogative ≠ Polarity4.corrective ∧
    Polarity4.interrogative ≠ Polarity4.gate ∧
    Polarity4.interrogative ≠ Polarity4.constructive ∧
    Polarity4.corrective ≠ Polarity4.gate ∧
    Polarity4.constructive ≠ Polarity4.gate := by
  decide

/-- Three anti-skill grafting sites inherited from `002_oeop/atlas/13`. -/
inductive GraftSite where
  | vertex : GraftSite
  | edge   : GraftSite
  | tree   : GraftSite
  deriving Repr, DecidableEq

def allGraftSites : List GraftSite := [.vertex, .edge, .tree]

theorem allGraftSites_length : allGraftSites.length = 3 := rfl

/-- Preflight guard binding a `NodeAntiOp` detector to a `GraftSite`, optional
    target operation ID, slot index, and expected colour. -/
structure GraftGuard where
  site           : GraftSite
  targetOpId     : Option Nat
  slot           : Option Nat
  expectedColour : Option Colour
  detector       : NodeAntiOp

/-- Structural preflight validity of a `GraftGuard` against a `PlanarTree`:
    - A global guard has `(targetOpId = none, slot = none, expectedColour = none)`.
    - A `(none, some _)` global slot binding is refused fail-closed.
    - A named vertex guard `(some opId, some s, _)` requires every matching op in `treeOps t`
      to have `s < op.inputs.length` and matching `expectedColour` when specified. -/
def GraftGuard.preflightBool (g : GraftGuard) (t : PlanarTree) : Bool :=
  if ! (g.detector.polarity == Polarity.minus) then
    false
  else
    match g.targetOpId, g.slot with
    | none, none => g.expectedColour.isNone
    | none, some _ => false
    | some _, none => false
    | some opId, some s =>
      let matching := (treeOps t).filter (fun op => op.id == opId)
      !matching.isEmpty &&
      matching.all (fun op =>
        if h : s < op.inputs.length then
          match g.expectedColour with
          | none => true
          | some c => op.inputs[s] == c
        else
          false)

theorem graftGuard_rejects_global_slot (site : GraftSite) (s : Nat) (c : Option Colour)
    (d : NodeAntiOp) (t : PlanarTree) :
    (GraftGuard.mk site none (some s) c d).preflightBool t = false := by
  unfold GraftGuard.preflightBool
  simp

theorem graftGuard_rejects_non_interrogative (g : GraftGuard) (t : PlanarTree)
    (h : g.detector.polarity = Polarity.plus) :
    g.preflightBool t = false := by
  unfold GraftGuard.preflightBool
  simp [h]

/-- Dual-control fixture pair (Prime Law 6): a known defect `posTree` that must trigger
    refusal, and a clean `negTree` that must clear with zero findings. -/
structure DualControlFixture where
  posTree : PlanarTree
  negTree : PlanarTree

def DualControlPassed (d : NodeAntiOp) (fx : DualControlFixture) : Prop :=
  d.polarity = Polarity.minus ∧
  (∃ code, screenTree [d] fx.posTree = GateOutcome.refused code) ∧
  screenTree [d] fx.negTree = GateOutcome.cleared

def dualControlPassedBool (d : NodeAntiOp) (fx : DualControlFixture) : Bool :=
  (d.polarity == Polarity.minus) &&
  (match screenTree [d] fx.posTree with
   | GateOutcome.refused _ => true
   | GateOutcome.cleared => false) &&
  (screenTree [d] fx.negTree == GateOutcome.cleared)

theorem dualControlPassedBool_iff (d : NodeAntiOp) (fx : DualControlFixture) :
    dualControlPassedBool d fx = true ↔ DualControlPassed d fx := by
  unfold dualControlPassedBool DualControlPassed
  cases hpol : d.polarity with
  | plus =>
    simp
  | minus =>
    cases hpos : screenTree [d] fx.posTree with
    | cleared =>
      simp
    | refused c =>
      cases hneg : screenTree [d] fx.negTree with
      | cleared =>
        simp
      | refused c2 =>
        simp

/-! ### Finding Records, Repair Proposals & Finding Non-Erasure Monotonicity (Laws 4 & 8) -/

/-- Typed finding emitted by an interrogative detector (`O^-`) at a specific site. -/
structure FindingRecord where
  detectorId : Nat
  opId       : Nat
  code       : RefusalCode
  site       : GraftSite
  deriving Repr, DecidableEq

/-- Collect structured `FindingRecord`s for a single operation across `detectors`. -/
def collectOpFindings (detectors : List NodeAntiOp) (site : GraftSite) (op : OperadOp) :
    List FindingRecord :=
  detectors.filterMap (fun d =>
    match d.checkOp op with
    | some code => some { detectorId := d.detectorId, opId := op.id, code := code, site := site }
    | none => none)

/-- Evaluate interrogative detectors (`O^-`) across `t` returning the subject unchanged
    alongside typed `FindingRecord`s (Law 1: Subject Preservation). -/
def evaluateInterrogative (detectors : List NodeAntiOp) (site : GraftSite) (t : PlanarTree) :
    PlanarTree × List FindingRecord :=
  (t, (treeOps t).flatMap (collectOpFindings detectors site))

theorem interrogative_preserves_subject
    (detectors : List NodeAntiOp) (site : GraftSite) (t : PlanarTree) :
    (evaluateInterrogative detectors site t).1 = t := rfl

/-- Finding Non-Erasure Monotonicity (Prime Law 8) for `evaluateInterrogative`:
    extending a detector list never erases an earlier finding. -/
theorem findingMonotonicity_interrogative_append
    (d₁ d₂ : List NodeAntiOp) (site : GraftSite) (t : PlanarTree) (f : FindingRecord)
    (hf : f ∈ (evaluateInterrogative d₁ site t).2) :
    f ∈ (evaluateInterrogative (d₁ ++ d₂) site t).2 := by
  simp only [evaluateInterrogative, List.mem_flatMap, collectOpFindings, List.mem_filterMap] at hf ⊢
  obtain ⟨op, hop, d, hd, hcheck⟩ := hf
  exact ⟨op, hop, d, List.mem_append_left d₂ hd, hcheck⟩

/-- Append-only finding ledger tracking both active unresolved findings and
    immutable historical findings. -/
structure FindingLedger where
  activeFindings     : List FindingRecord
  historicalFindings : List FindingRecord
  terms              : Terms
  deriving Repr, DecidableEq

/-- Explicit resolution witness pairing a finding with recheck clearance status. -/
structure ResolutionWitness where
  finding        : FindingRecord
  recheckCleared : Bool
  evidenceTag    : String
  deriving Repr, DecidableEq

/-- Immutable repair proposal emitted by a corrective operation (`Polarity4.corrective`).
    Retains the `originalSubject` and `priorFindings` unchanged and carries `AuthorityEffect.none`. -/
structure RepairProposal where
  repairOpId      : Nat
  repairName      : String
  polarity        : Polarity4
  originalSubject : PlanarTree
  candidateTree   : PlanarTree
  priorFindings   : List FindingRecord
  holdsOn         : Terms
  authorityEffect : AuthorityEffect
  authorizedBy    : AuthorizedBy
  deriving Repr, DecidableEq

/-- Corrective operation (`Polarity4.corrective`) separated from `O^-` detection. -/
structure CorrectiveOp where
  opId             : Nat
  name             : String
  proposeCandidate : PlanarTree → List FindingRecord → PlanarTree
  terms            : Terms

def CorrectiveOp.polarity (_ : CorrectiveOp) : Polarity4 :=
  Polarity4.corrective

/-- Run a corrective operation to produce a non-authoritative `RepairProposal`
    without mutating `subject` or erasing `priorFindings`. -/
def CorrectiveOp.run (cop : CorrectiveOp) (subject : PlanarTree)
    (priorFindings : List FindingRecord) : RepairProposal :=
  { repairOpId := cop.opId
  , repairName := cop.name
  , polarity := Polarity4.corrective
  , originalSubject := subject
  , candidateTree := cop.proposeCandidate subject priorFindings
  , priorFindings := priorFindings
  , holdsOn := cop.terms
  , authorityEffect := AuthorityEffect.none
  , authorizedBy := AuthorizedBy.none
  }

/-- Detection–repair orthogonality (Prime Law 4): running a `CorrectiveOp`
    always yields `polarity = .corrective` (never `.interrogative` or `.gate`),
    preserves `originalSubject` and `priorFindings` verbatim, and carries
    `AuthorityEffect.none` and `AuthorizedBy.none`. -/
theorem corrective_preserves_subject_and_findings
    (cop : CorrectiveOp) (subject : PlanarTree) (prior : List FindingRecord) :
    (cop.run subject prior).polarity = Polarity4.corrective ∧
    (cop.run subject prior).polarity ≠ Polarity4.interrogative ∧
    (cop.run subject prior).originalSubject = subject ∧
    (cop.run subject prior).priorFindings = prior ∧
    (cop.run subject prior).authorityEffect = AuthorityEffect.none ∧
    (cop.run subject prior).authorizedBy = AuthorizedBy.none :=
  ⟨rfl, by simp [CorrectiveOp.run], rfl, rfl, rfl, rfl⟩

/-- Result of applying a repair step followed by mandatory independent `O^-` re-screening. -/
structure RepairStepResult where
  proposal       : RepairProposal
  nextLedger     : FindingLedger
  recheckOutcome : GateOutcome
  deriving Repr, DecidableEq

/-- Execute a repair proposal and re-screen `candidateTree` with `detectors`.
    - `historicalFindings` is strictly append-only (never erased).
    - Prior `activeFindings` are retained unless explicitly resolved by a `ResolutionWitness`
      AND the re-screen of `candidateTree` returns `GateOutcome.cleared`. -/
def applyRepairStep
    (detectors : List NodeAntiOp) (site : GraftSite)
    (cop : CorrectiveOp) (ledger : FindingLedger) (subject : PlanarTree)
    (resolutions : List ResolutionWitness) : RepairStepResult :=
  let proposal := cop.run subject ledger.activeFindings
  let recheckOutcome := screenTree detectors proposal.candidateTree
  let newFindings := (evaluateInterrogative detectors site proposal.candidateTree).2
  let retainedActive :=
    match recheckOutcome with
    | GateOutcome.cleared =>
      ledger.activeFindings.filter (fun f =>
        !(resolutions.any (fun w => w.recheckCleared && (w.finding == f))))
    | GateOutcome.refused _ =>
      ledger.activeFindings
  let nextLedger : FindingLedger :=
    { activeFindings := retainedActive ++ newFindings
    , historicalFindings := ledger.historicalFindings ++ newFindings
    , terms := Terms.combine ledger.terms cop.terms
    }
  { proposal := proposal
  , nextLedger := nextLedger
  , recheckOutcome := recheckOutcome
  }

/-- Prime Law 8 (Finding Non-Erasure Monotonicity across repair steps):
    every finding in `historicalFindings` before a repair step remains in
    `historicalFindings` after the repair step. -/
theorem findingMonotonicity_historical_across_repair
    (detectors : List NodeAntiOp) (site : GraftSite)
    (cop : CorrectiveOp) (ledger : FindingLedger) (subject : PlanarTree)
    (resolutions : List ResolutionWitness) (f : FindingRecord)
    (hf : f ∈ ledger.historicalFindings) :
    f ∈ (applyRepairStep detectors site cop ledger subject resolutions).nextLedger.historicalFindings := by
  unfold applyRepairStep
  dsimp only
  exact List.mem_append_left _ hf

/-- Prime Law 8 (Active Finding Non-Erasure without verified resolution):
    when `resolutions = []` (no explicit `ResolutionWitness`), every active finding
    prior to the repair step remains in `activeFindings` after the repair step. -/
theorem findingMonotonicity_active_without_resolution
    (detectors : List NodeAntiOp) (site : GraftSite)
    (cop : CorrectiveOp) (ledger : FindingLedger) (subject : PlanarTree)
    (f : FindingRecord) (hf : f ∈ ledger.activeFindings) :
    f ∈ (applyRepairStep detectors site cop ledger subject []).nextLedger.activeFindings := by
  unfold applyRepairStep
  dsimp only
  apply List.mem_append_left
  cases hrec : screenTree detectors (cop.run subject ledger.activeFindings).candidateTree with
  | cleared =>
    simp [List.mem_filter, hf]
  | refused _ =>
    exact hf

/-- Prime Law 4 + Fail-Closed Re-Screening:
    if any `O^-` detector fires on the repaired `candidateTree`, `applyRepairStep`
    cannot clear (`recheckOutcome` fails closed) and all prior active findings are retained. -/
theorem repairStep_refused_retains_all_active
    (detectors : List NodeAntiOp) (site : GraftSite)
    (cop : CorrectiveOp) (ledger : FindingLedger) (subject : PlanarTree)
    (resolutions : List ResolutionWitness)
    (op : OperadOp) (d : NodeAntiOp) (code : RefusalCode)
    (hop : op ∈ treeOps (cop.run subject ledger.activeFindings).candidateTree)
    (hd : d ∈ detectors) (hfire : d.checkOp op = some code) :
    (∃ rcode, (applyRepairStep detectors site cop ledger subject resolutions).recheckOutcome =
      GateOutcome.refused rcode) ∧
    (∀ f ∈ ledger.activeFindings,
      f ∈ (applyRepairStep detectors site cop ledger subject resolutions).nextLedger.activeFindings) := by
  obtain ⟨rcode, hrec⟩ :=
    screenTree_fail_closed detectors (cop.run subject ledger.activeFindings).candidateTree
      op d code hop hd hfire
  refine ⟨⟨rcode, hrec⟩, ?_⟩
  intro f hf
  unfold applyRepairStep
  dsimp only
  rw [hrec]
  exact List.mem_append_left _ hf

/-! ### Non-Authoritative Gate Projection (`Polarity4.gate`) -/

/-- Non-authoritative gate disposition (`hold | repair | refuse`). -/
inductive Gate4Disposition where
  | hold   : Gate4Disposition
  | repair : Gate4Disposition
  | refuse : Gate4Disposition
  deriving Repr, DecidableEq

/-- Sovereign `Gate4Receipt` carrying `AuthorityEffect.none` and `AuthorizedBy.none`. -/
structure Gate4Receipt where
  subject            : PlanarTree
  polarity           : Polarity4
  disposition        : Gate4Disposition
  unresolvedFindings : List FindingRecord
  holdsOn            : Terms
  suppliesTerms      : Terms
  authorityEffect    : AuthorityEffect
  authorizedBy       : AuthorizedBy
  deriving Repr, DecidableEq

/-- Project a `FindingLedger` and optional repair-pending flag to a fail-closed `Gate4Receipt`.
    Any non-empty `unresolvedFindings` forces `Gate4Disposition.refuse`. -/
def evaluateGate4 (subject : PlanarTree) (ledger : FindingLedger)
    (repairPending : Bool) : Gate4Receipt :=
  let disp :=
    if !ledger.activeFindings.isEmpty then
      Gate4Disposition.refuse
    else if repairPending then
      Gate4Disposition.repair
    else
      Gate4Disposition.hold
  { subject := subject
  , polarity := Polarity4.gate
  , disposition := disp
  , unresolvedFindings := ledger.activeFindings
  , holdsOn := ledger.terms
  , suppliesTerms := ledger.terms
  , authorityEffect := AuthorityEffect.none
  , authorizedBy := AuthorizedBy.none
  }

theorem gate4_non_authority (subject : PlanarTree) (ledger : FindingLedger) (rp : Bool) :
    (evaluateGate4 subject ledger rp).polarity = Polarity4.gate ∧
    (evaluateGate4 subject ledger rp).authorityEffect = AuthorityEffect.none ∧
    (evaluateGate4 subject ledger rp).authorizedBy = AuthorizedBy.none :=
  ⟨rfl, rfl, rfl⟩

theorem gate4_refuses_when_findings_nonempty
    (subject : PlanarTree) (ledger : FindingLedger) (rp : Bool)
    (hne : ledger.activeFindings ≠ []) :
    (evaluateGate4 subject ledger rp).disposition = Gate4Disposition.refuse := by
  unfold evaluateGate4
  cases h : ledger.activeFindings with
  | nil => exact False.elim (hne h)
  | cons _ _ => simp

end OmegaEngine.Moscow.Operads.Polarized
