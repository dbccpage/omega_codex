import Init
import OmegaEngine.Moscow.Operads.Colours
import OmegaEngine.Moscow.Operads.Planar

/-!
# Woland Swarm Operads Formalization

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Consolidated formalization uniting `WolandSwarmCore`, `WolandSwarmMachine`,
`WasOperads`, and `formal_operad_contract.md` obligations:
1. `SwarmSpecialization`: narrowing closure under `graftAt` (`PortName` & `SwarmWing`
   subsets never widen under specialization or composition).
2. `SkillOperand`: promotion gate (`Promoted`-only filter soundness, count `≤ 3`,
   total tokens `≤ 1200`, per-operand `≤ 1600` bytes and `≤ 400` tokens).
3. `TwoSignalScreen`: `ImmuneScreenPort` truth table (`AllowDiagnostic`, `DiagnosticOnly`,
   `Quarantine`, and `TWO_SIGNAL_COLLAPSE` refusal on Signal 2 alone or forbidden observer).
4. `WorkflowQuotient`: adjacent idempotent reduction (`A ∘ A = A`) preserving
   noncommuting order and port matching.
5. `GateIdeal`: two-sided hereditary rejection closure under `graftAt`, establishing
   that `identityTree` remains outside any non-trivial ideal seeded by non-identity failures.
6. `ExplicitInputAction`: constructive finite bijections `InputPerm n` on external input
   slots, `graftPerm`, `ReindexedTree`, equivariance with `graftAt`, and nested/disjoint laws.
7. `DemandStep` / `HostStep`: witness tower `demandStep s d b = s - d + b`, `addXrx`
   refusal, and `HostStep` indexed by `AuthorityEffect.none`.
-/

namespace OmegaEngine.Moscow.Operads.WolandSwarm

open OmegaEngine.Moscow.Operads

/-! ## Section 1: `SwarmSpecialization` Narrowing Closure -/

/-- Closed set of 11 estate ports a specialized swarm may be licensed to use. -/
inductive PortName where
  | adversaryRuntime : PortName
  | nativeBout       : PortName
  | seatTransport    : PortName
  | sgtEmission      : PortName
  | immuneAntibodies : PortName
  | oewasLearning    : PortName
  | oewasAntiSkill   : PortName
  | promptGenealogy  : PortName
  | codaEvaluation   : PortName
  | lggrGluing       : PortName
  | envelopeStore    : PortName
  deriving Repr, DecidableEq

def allPortNames : List PortName :=
  [ .adversaryRuntime, .nativeBout, .seatTransport, .sgtEmission
  , .immuneAntibodies, .oewasLearning, .oewasAntiSkill, .promptGenealogy
  , .codaEvaluation, .lggrGluing, .envelopeStore ]

theorem allPortNames_length : allPortNames.length = 11 := rfl
theorem allPortNames_nodup : allPortNames.Nodup := by decide

/-- Closed set of 7 routing terminals matching `core_types::routing::RoutingTerminal`. -/
inductive RoutingTerminal where
  | checkPassed   : RoutingTerminal
  | requiresLift  : RoutingTerminal
  | repair        : RoutingTerminal
  | refusal       : RoutingTerminal
  | noRule        : RoutingTerminal
  | budgetUnknown : RoutingTerminal
  | refused       : RoutingTerminal
  deriving Repr, DecidableEq

def allRoutingTerminals : List RoutingTerminal :=
  [.checkPassed, .requiresLift, .repair, .refusal, .noRule, .budgetUnknown, .refused]

theorem allRoutingTerminals_length : allRoutingTerminals.length = 7 := rfl

/-- Exact integer per-bout budget ceilings (`maxCostMicroUsd = 0` disables paid dispatch). -/
structure BudgetCeiling where
  maxRounds       : Nat
  computeBudget   : Nat
  maxCostMicroUsd : Nat
  deriving Repr, DecidableEq

def BudgetCeiling.within (child parent : BudgetCeiling) : Prop :=
  child.maxRounds ≤ parent.maxRounds ∧
  child.computeBudget ≤ parent.computeBudget ∧
  child.maxCostMicroUsd ≤ parent.maxCostMicroUsd

def BudgetCeiling.withinBool (child parent : BudgetCeiling) : Bool :=
  decide (child.maxRounds ≤ parent.maxRounds) &&
  decide (child.computeBudget ≤ parent.computeBudget) &&
  decide (child.maxCostMicroUsd ≤ parent.maxCostMicroUsd)

theorem budgetCeiling_withinBool_iff (c p : BudgetCeiling) :
    c.withinBool p = true ↔ c.within p := by
  unfold BudgetCeiling.withinBool BudgetCeiling.within
  simp [and_assoc]

/-- Typed specialization contract for a Woland swarm instance. -/
structure SwarmSpecialization where
  specId           : String
  allowedWings     : List SwarmWing
  licensedPorts    : List PortName
  routingTerminals : List RoutingTerminal
  budget           : BudgetCeiling
  authorityEffect  : AuthorityEffect
  authorizedBy     : AuthorizedBy
  deriving Repr, DecidableEq

/-- Narrowing relation: `child` narrows `parent` iff wings, ports, terminals, and
    budget ceilings are all contained within `parent`'s bounds (zero widening). -/
def Narrows (child parent : SwarmSpecialization) : Prop :=
  (∀ w ∈ child.allowedWings, w ∈ parent.allowedWings) ∧
  (∀ p ∈ child.licensedPorts, p ∈ parent.licensedPorts) ∧
  (∀ rt ∈ child.routingTerminals, rt ∈ parent.routingTerminals) ∧
  child.budget.within parent.budget

def narrowsBool (child parent : SwarmSpecialization) : Bool :=
  child.allowedWings.all (fun w => parent.allowedWings.contains w) &&
  child.licensedPorts.all (fun p => parent.licensedPorts.contains p) &&
  child.routingTerminals.all (fun rt => parent.routingTerminals.contains rt) &&
  child.budget.withinBool parent.budget

theorem narrowsBool_iff (child parent : SwarmSpecialization) :
    narrowsBool child parent = true ↔ Narrows child parent := by
  unfold narrowsBool Narrows
  simp [budgetCeiling_withinBool_iff, List.all_eq_true, and_assoc]

theorem narrows_refl (s : SwarmSpecialization) : Narrows s s :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem narrows_trans {a b c : SwarmSpecialization}
    (hab : Narrows a b) (hbc : Narrows b c) : Narrows a c :=
  ⟨ fun w hw => hbc.1 w (hab.1 w hw)
  , fun p hp => hbc.2.1 p (hab.2.1 p hp)
  , fun rt hrt => hbc.2.2.1 rt (hab.2.2.1 rt hrt)
  , ⟨ Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1
    , Nat.le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1
    , Nat.le_trans hab.2.2.2.2.2 hbc.2.2.2.2.2 ⟩ ⟩

/-- Port confinement predicate for a `PlanarTree` under a port assignment `opPort`. -/
def TreeInPorts (ports : List PortName) (opPort : OperadOp → PortName) (t : PlanarTree) : Prop :=
  ∀ op ∈ treeOps t, opPort op ∈ ports

/-- Combined specialization confinement for a `PlanarTree`: every operation's wing and
    assigned `PortName` lie inside `spec`. -/
def TreeInSpecialization (spec : SwarmSpecialization) (opPort : OperadOp → PortName)
    (t : PlanarTree) : Prop :=
  TreeInWings spec.allowedWings t ∧ TreeInPorts spec.licensedPorts opPort t

theorem graftAt_preserves_ports
    (ports : List PortName) (opPort : OperadOp → PortName)
    (t u r : PlanarTree) (i : Nat)
    (ht : TreeInPorts ports opPort t) (hu : TreeInPorts ports opPort u)
    (hg : graftAt t i u = some r) :
    TreeInPorts ports opPort r := by
  intro op hop
  cases (mem_treeOps_graftAt hg).mp hop with
  | inl hopt => exact ht op hopt
  | inr hopu => exact hu op hopu

theorem graftAt_preserves_specialization
    (spec : SwarmSpecialization) (opPort : OperadOp → PortName)
    (t u r : PlanarTree) (i : Nat)
    (ht : TreeInSpecialization spec opPort t)
    (hu : TreeInSpecialization spec opPort u)
    (hg : graftAt t i u = some r) :
    TreeInSpecialization spec opPort r :=
  ⟨ graftAt_preserves_wings spec.allowedWings t u r i ht.1 hu.1 hg
  , graftAt_preserves_ports spec.licensedPorts opPort t u r i ht.2 hu.2 hg ⟩

theorem narrowing_preserves_tree_specialization
    {child parent : SwarmSpecialization} (opPort : OperadOp → PortName) (t : PlanarTree)
    (hnar : Narrows child parent) (ht : TreeInSpecialization child opPort t) :
    TreeInSpecialization parent opPort t :=
  ⟨ fun op hop => hnar.1 op.wing (ht.1 op hop)
  , fun op hop => hnar.2.1 (opPort op) (ht.2 op hop) ⟩

/-! ## Section 2: `SkillOperand` Promotion Gate (`Promoted`-only, `≤ 3`, `≤ 1200` tokens) -/

def maxOperandBytes : Nat := 1600
def maxOperandTokens : Nat := 400
def maxInjectedOperands : Nat := 3
def maxTotalInjectedTokens : Nat := 1200

inductive OperandStatus where
  | candidate  : OperandStatus
  | promoted   : OperandStatus
  | suppressed : OperandStatus
  deriving Repr, DecidableEq

structure SkillOperand where
  operandId       : String
  sourceColour    : Colour
  targetColour    : Colour
  ddcMotif        : List DdcOp
  bytesLen        : Nat
  tokenEstimate   : Nat
  status          : OperandStatus
  authorityEffect : AuthorityEffect
  deriving Repr, DecidableEq

def SkillOperand.sizeValid (op : SkillOperand) : Bool :=
  decide (op.bytesLen ≤ maxOperandBytes) &&
  decide (op.tokenEstimate ≤ maxOperandTokens)

inductive OperandFilterRefusal where
  | unpromotedOperandRefused (operandId : String) (status : OperandStatus) : OperandFilterRefusal
  | sizeValidationFailed (operandId : String) : OperandFilterRefusal
  | colourMismatch (expected actual : Colour) : OperandFilterRefusal
  deriving Repr, DecidableEq

def sumOperandTokens : List SkillOperand → Nat
  | [] => 0
  | op :: rest => op.tokenEstimate + sumOperandTokens rest

/-- Checked operand selection matching `symbol_host_runtime/operand.rs` (`OBS-05`):
    refuses any unpromoted (`candidate` / `suppressed`), oversized, or colour-mismatched
    operand fail-closed, and caps injection at `≤ 3` operands and `≤ 1200` total tokens. -/
def selectOperandsAux
    (target : Option Colour) (acc : List SkillOperand) (accTokens : Nat) :
    List SkillOperand → Except OperandFilterRefusal (List SkillOperand)
  | [] => Except.ok acc.reverse
  | op :: rest =>
    if op.status != OperandStatus.promoted then
      Except.error (OperandFilterRefusal.unpromotedOperandRefused op.operandId op.status)
    else if !op.sizeValid then
      Except.error (OperandFilterRefusal.sizeValidationFailed op.operandId)
    else
      let colourOk := match target with
        | none => true
        | some c => op.targetColour == c
      if !colourOk then
        match target with
        | some c => Except.error (OperandFilterRefusal.colourMismatch c op.targetColour)
        | none => Except.ok acc.reverse
      else if acc.length ≥ maxInjectedOperands || accTokens + op.tokenEstimate > maxTotalInjectedTokens then
        Except.ok acc.reverse
      else
        selectOperandsAux target (op :: acc) (accTokens + op.tokenEstimate) rest

def selectOperandsChecked (ops : List SkillOperand) (target : Option Colour) :
    Except OperandFilterRefusal (List SkillOperand) :=
  selectOperandsAux target [] 0 ops

private theorem sumOperandTokens_append (xs ys : List SkillOperand) :
    sumOperandTokens (xs ++ ys) = sumOperandTokens xs + sumOperandTokens ys := by
  induction xs with
  | nil => simp [sumOperandTokens]
  | cons x xs ih =>
    simp [sumOperandTokens, ih]
    omega

private theorem sumOperandTokens_reverse (xs : List SkillOperand) :
    sumOperandTokens xs.reverse = sumOperandTokens xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, sumOperandTokens_append, ih, sumOperandTokens]
    omega

private theorem selectOperandsAux_invariant
    (target : Option Colour) (acc : List SkillOperand) (accTokens : Nat)
    (ops picked : List SkillOperand)
    (haccProm : ∀ o ∈ acc, o.status = OperandStatus.promoted)
    (haccSize : ∀ o ∈ acc, o.bytesLen ≤ maxOperandBytes ∧ o.tokenEstimate ≤ maxOperandTokens)
    (haccLen : acc.length ≤ maxInjectedOperands)
    (haccTokSum : sumOperandTokens acc = accTokens)
    (haccTokBound : accTokens ≤ maxTotalInjectedTokens)
    (hres : selectOperandsAux target acc accTokens ops = Except.ok picked) :
    (∀ o ∈ picked, o.status = OperandStatus.promoted) ∧
    (∀ o ∈ picked, o.bytesLen ≤ maxOperandBytes ∧ o.tokenEstimate ≤ maxOperandTokens) ∧
    picked.length ≤ maxInjectedOperands ∧
    sumOperandTokens picked ≤ maxTotalInjectedTokens := by
  induction ops generalizing acc accTokens with
  | nil =>
    simp only [selectOperandsAux, Except.ok.injEq] at hres
    subst hres
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho; exact haccProm o (List.mem_reverse.mp ho)
    · intro o ho; exact haccSize o (List.mem_reverse.mp ho)
    · simpa [List.length_reverse] using haccLen
    · rw [sumOperandTokens_reverse, haccTokSum]; exact haccTokBound
  | cons op rest ih =>
    simp only [selectOperandsAux] at hres
    by_cases hst : op.status = OperandStatus.promoted
    · have hne : (op.status != OperandStatus.promoted) = false := by simp [hst]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hsz : op.sizeValid = true
      · simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        have hopSize : op.bytesLen ≤ maxOperandBytes ∧ op.tokenEstimate ≤ maxOperandTokens := by
          unfold SkillOperand.sizeValid at hsz
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
          exact hsz
        cases hcolOk : (match target with | none => true | some c => op.targetColour == c) with
        | true =>
          simp only [hcolOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hcap : acc.length ≥ maxInjectedOperands || accTokens + op.tokenEstimate > maxTotalInjectedTokens
          · simp only [hcap, ↓reduceIte, Except.ok.injEq] at hres
            subst hres
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro o ho; exact haccProm o (List.mem_reverse.mp ho)
            · intro o ho; exact haccSize o (List.mem_reverse.mp ho)
            · simpa [List.length_reverse] using haccLen
            · rw [sumOperandTokens_reverse, haccTokSum]; exact haccTokBound
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte] at hres
            have hcap' : ¬ (acc.length ≥ maxInjectedOperands) ∧ ¬ (accTokens + op.tokenEstimate > maxTotalInjectedTokens) := by
              cases h1 : decide (acc.length ≥ maxInjectedOperands) <;>
                cases h2 : decide (accTokens + op.tokenEstimate > maxTotalInjectedTokens) <;>
                simp_all
            have hnewLen : (op :: acc).length ≤ maxInjectedOperands := by
              simp only [List.length_cons]; omega
            have hnewTokBound : accTokens + op.tokenEstimate ≤ maxTotalInjectedTokens := by omega
            have hnewTokSum : sumOperandTokens (op :: acc) = accTokens + op.tokenEstimate := by
              simp only [sumOperandTokens, haccTokSum]; omega
            apply ih (op :: acc) (accTokens + op.tokenEstimate) _ _ hnewLen hnewTokSum hnewTokBound hres
            · intro o ho
              cases List.mem_cons.mp ho with
              | inl heq => subst heq; exact hst
              | inr hmem => exact haccProm o hmem
            · intro o ho
              cases List.mem_cons.mp ho with
              | inl heq => subst heq; exact hopSize
              | inr hmem => exact haccSize o hmem
        | false =>
          simp only [hcolOk, Bool.not_false, ↓reduceIte] at hres
          cases target with
          | none => simp at hcolOk
          | some c => simp at hres
      · have hnsz : op.sizeValid = false := Bool.eq_false_iff.mpr hsz
        simp only [hnsz, Bool.not_false, ↓reduceIte] at hres
        cases hres
    · have hne : (op.status != OperandStatus.promoted) = true := bne_iff_ne.mpr hst
      simp only [hne, ↓reduceIte] at hres
      cases hres

theorem selectOperandsChecked_sound
    (ops : List SkillOperand) (target : Option Colour) (picked : List SkillOperand)
    (hres : selectOperandsChecked ops target = Except.ok picked) :
    (∀ o ∈ picked, o.status = OperandStatus.promoted) ∧
    (∀ o ∈ picked, o.bytesLen ≤ maxOperandBytes ∧ o.tokenEstimate ≤ maxOperandTokens) ∧
    picked.length ≤ 3 ∧
    sumOperandTokens picked ≤ 1200 := by
  exact selectOperandsAux_invariant target [] 0 ops picked
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (by decide)
    rfl
    (by decide)
    hres

theorem selectOperandsChecked_refuses_unpromoted_head
    (op : SkillOperand) (rest : List SkillOperand) (target : Option Colour)
    (hne : op.status ≠ OperandStatus.promoted) :
    selectOperandsChecked (op :: rest) target =
      Except.error (OperandFilterRefusal.unpromotedOperandRefused op.operandId op.status) := by
  unfold selectOperandsChecked selectOperandsAux
  have h : (op.status != OperandStatus.promoted) = true := bne_iff_ne.mpr hne
  simp [h]

/-! ## Section 3: `TwoSignalScreen` (`ImmuneScreenPort` Truth Table) -/

inductive ImmuneScreenDisposition where
  | allowDiagnostic   : ImmuneScreenDisposition
  | diagnosticOnly    : ImmuneScreenDisposition
  | quarantine        : ImmuneScreenDisposition
  | twoSignalCollapse : ImmuneScreenDisposition
  deriving Repr, DecidableEq

structure TwoSignalScreenOutcome where
  disposition     : ImmuneScreenDisposition
  bothSignalsPath : Bool
  authorityEffect : AuthorityEffect
  authorizedBy    : AuthorizedBy
  deriving Repr, DecidableEq

/-- Two-signal danger gate truth table:
    - Signal 2 with non-independent observer -> `twoSignalCollapse` (`bothSignalsPath = false`)
    - Signal 2 alone (`signal1 = false`) -> `twoSignalCollapse` (`bothSignalsPath = false`)
    - Both Signal 1 and independent Signal 2 -> `quarantine` (`bothSignalsPath = true`)
    - Signal 1 alone -> `diagnosticOnly`
    - Neither signal -> `allowDiagnostic`. -/
def twoSignalScreen (signal1 signal2 independentObserver : Bool) : TwoSignalScreenOutcome :=
  if signal2 && !independentObserver then
    { disposition := .twoSignalCollapse, bothSignalsPath := false
    , authorityEffect := .none, authorizedBy := .none }
  else if signal2 && !signal1 then
    { disposition := .twoSignalCollapse, bothSignalsPath := false
    , authorityEffect := .none, authorizedBy := .none }
  else if signal1 && signal2 then
    { disposition := .quarantine, bothSignalsPath := true
    , authorityEffect := .none, authorizedBy := .none }
  else if signal1 then
    { disposition := .diagnosticOnly, bothSignalsPath := false
    , authorityEffect := .none, authorizedBy := .none }
  else
    { disposition := .allowDiagnostic, bothSignalsPath := false
    , authorityEffect := .none, authorizedBy := .none }

theorem twoSignalScreen_both_quarantines :
    (twoSignalScreen true true true).disposition = .quarantine ∧
    (twoSignalScreen true true true).bothSignalsPath = true := ⟨rfl, rfl⟩

theorem twoSignalScreen_signal2_alone_collapses (indep : Bool) :
    (twoSignalScreen false true indep).disposition = .twoSignalCollapse ∧
    (twoSignalScreen false true indep).bothSignalsPath = false := by
  cases indep <;> decide

theorem twoSignalScreen_non_independent_collapses (s1 : Bool) :
    (twoSignalScreen s1 true false).disposition = .twoSignalCollapse ∧
    (twoSignalScreen s1 true false).bothSignalsPath = false := by
  cases s1 <;> decide

theorem twoSignalScreen_clean_allows_diagnostic (indep : Bool) :
    (twoSignalScreen false false indep).disposition = .allowDiagnostic ∧
    (twoSignalScreen false false indep).bothSignalsPath = false := by
  cases indep <;> decide

theorem twoSignalScreen_non_authority (s1 s2 indep : Bool) :
    (twoSignalScreen s1 s2 indep).authorityEffect = .none ∧
    (twoSignalScreen s1 s2 indep).authorizedBy = .none := by
  cases s1 <;> cases s2 <;> cases indep <;> decide

/-! ## Section 4: `WorkflowQuotient` (`A ∘ A = A`, Order-Preserving, Port-Checked) -/

structure WorkflowStage where
  opId         : String
  inputColour  : Colour
  outputColour : Colour
  idempotent   : Bool
  costTokens   : Nat
  deriving Repr, DecidableEq

inductive WorkflowRefusal where
  | emptyWorkflowStages : WorkflowRefusal
  | portMismatch        : WorkflowRefusal
  deriving Repr, DecidableEq

/-- Check pairwise adjacent port connectivity `s_i.outputColour = s_{i+1}.inputColour`. -/
def portsMatch : List WorkflowStage → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a.outputColour == b.inputColour) && portsMatch (b :: rest)

/-- Structural helper for adjacent idempotent stage reduction (`A ∘ A = A`). -/
def reduceStagesAux (prev : WorkflowStage) : List WorkflowStage → List WorkflowStage
  | [] => [prev]
  | b :: rest =>
    if prev.idempotent && b.idempotent && (prev == b) then
      reduceStagesAux prev rest
    else
      prev :: reduceStagesAux b rest

/-- Collapse adjacent identical idempotent stages (`A ∘ A = A`) from left to right,
    strictly preserving noncommuting stage order and non-idempotent repeats. -/
def reduceStages : List WorkflowStage → List WorkflowStage
  | [] => []
  | a :: rest => reduceStagesAux a rest

/-- Checked workflow quotient entry point returning typed refusals on empty or
    port-mismatched stage sequences. -/
def validateAndReduceWorkflow (stages : List WorkflowStage) :
    Except WorkflowRefusal (List WorkflowStage) :=
  match stages with
  | [] => Except.error WorkflowRefusal.emptyWorkflowStages
  | _ =>
    if portsMatch stages then
      Except.ok (reduceStages stages)
    else
      Except.error WorkflowRefusal.portMismatch

theorem workflowQuotient_idempotent_collapse (a : WorkflowStage) (h : a.idempotent = true) :
    reduceStages [a, a] = [a] := by
  simp [reduceStages, reduceStagesAux, h]

theorem workflowQuotient_non_idempotent_kept (a : WorkflowStage) (h : a.idempotent = false) :
    reduceStages [a, a] = [a, a] := by
  simp [reduceStages, reduceStagesAux, h]

theorem workflowQuotient_preserves_order (a b : WorkflowStage) (hne : a ≠ b) :
    reduceStages [a, b] = [a, b] ∧
    reduceStages [b, a] = [b, a] ∧
    reduceStages [a, b] ≠ reduceStages [b, a] := by
  have hab : (a == b) = false := beq_false_of_ne hne
  have hba : (b == a) = false := beq_false_of_ne hne.symm
  refine ⟨by simp [reduceStages, reduceStagesAux, hab], by simp [reduceStages, reduceStagesAux, hba], ?_⟩
  simp [reduceStages, reduceStagesAux, hab, hba, hne]

private theorem reduceStagesAux_head (prev : WorkflowStage) (rest : List WorkflowStage) :
    ∃ r, reduceStagesAux prev rest = prev :: r := by
  induction rest with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    unfold reduceStagesAux
    split
    · exact ih
    · exact ⟨reduceStagesAux b bs, rfl⟩

private theorem reduceStagesAux_idem (prev : WorkflowStage) (rest : List WorkflowStage) :
    reduceStages (reduceStagesAux prev rest) = reduceStagesAux prev rest := by
  induction rest generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    by_cases hcond : (prev.idempotent && b.idempotent && (prev == b)) = true
    · simp only [reduceStagesAux, hcond, ↓reduceIte]
      exact ih prev
    · have hfalse : (prev.idempotent && b.idempotent && (prev == b)) = false := Bool.eq_false_iff.mpr hcond
      simp only [reduceStagesAux, hfalse, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih b
      obtain ⟨r, hr⟩ := reduceStagesAux_head b bs
      rw [hr] at hrec ⊢
      have hres : reduceStages (prev :: b :: r) = prev :: reduceStagesAux b r := by
        simp [reduceStages, reduceStagesAux, hfalse]
      rw [hres]
      have hrb : reduceStages (b :: r) = reduceStagesAux b r := rfl
      rw [hrb] at hrec
      exact congrArg (prev :: ·) hrec

/-- Idempotence of the quotient reduction: `reduceStages (reduceStages xs) = reduceStages xs`. -/
theorem reduceStages_idem : ∀ (xs : List WorkflowStage),
    reduceStages (reduceStages xs) = reduceStages xs
  | [] => rfl
  | a :: rest => reduceStagesAux_idem a rest

private theorem reduceStagesAux_preserves_portsMatch (prev : WorkflowStage) (rest : List WorkflowStage) :
    portsMatch (prev :: rest) = true → portsMatch (reduceStagesAux prev rest) = true := by
  induction rest generalizing prev with
  | nil =>
    intro _
    rfl
  | cons b bs ih =>
    intro hp
    simp only [portsMatch, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hab, hrest⟩ := hp
    by_cases hcond : (prev.idempotent && b.idempotent && (prev == b)) = true
    · have heq : prev = b := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      simp only [reduceStagesAux, hcond, ↓reduceIte]
      rw [heq]
      exact ih b hrest
    · have hfalse : (prev.idempotent && b.idempotent && (prev == b)) = false := Bool.eq_false_iff.mpr hcond
      simp only [reduceStagesAux, hfalse, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih b hrest
      obtain ⟨r, hr⟩ := reduceStagesAux_head b bs
      rw [hr] at hrec ⊢
      simp [portsMatch, hab, hrec]

theorem reduceStages_preserves_portsMatch : ∀ (xs : List WorkflowStage),
    portsMatch xs = true → portsMatch (reduceStages xs) = true
  | [] => fun _ => rfl
  | a :: rest => reduceStagesAux_preserves_portsMatch a rest

/-! ## Section 5: `GateIdeal` (Two-Sided Hereditary Rejection Closure) -/

/-- Two-sided operadic ideal generated by a seed set of rejected execution trees.
    Matches Fresse §1.1.10 / `formal_operad_contract.md` §A4:
    if either operand of a successful `graftAt` is in the ideal, the composite is in the ideal. -/
inductive GateIdealGenerated (seed : PlanarTree → Prop) : PlanarTree → Prop where
  | ofSeed     {t : PlanarTree} : seed t → GateIdealGenerated seed t
  | graftLeft  {t u r : PlanarTree} {i : Nat} :
      GateIdealGenerated seed t → graftAt t i u = some r → GateIdealGenerated seed r
  | graftRight {t u r : PlanarTree} {i : Nat} :
      GateIdealGenerated seed u → graftAt t i u = some r → GateIdealGenerated seed r

theorem gateIdeal_two_sided_left (seed : PlanarTree → Prop)
    {t u r : PlanarTree} {i : Nat}
    (ht : GateIdealGenerated seed t) (hg : graftAt t i u = some r) :
    GateIdealGenerated seed r :=
  GateIdealGenerated.graftLeft ht hg

theorem gateIdeal_two_sided_right (seed : PlanarTree → Prop)
    {t u r : PlanarTree} {i : Nat}
    (hu : GateIdealGenerated seed u) (hg : graftAt t i u = some r) :
    GateIdealGenerated seed r :=
  GateIdealGenerated.graftRight hu hg

/-- Predicate asserting a tree contains at least one non-identity internal operation. -/
def hasNonIdentityOp (t : PlanarTree) : Bool :=
  (treeOps t).any (fun op => !op.isIdentity)

theorem identityTree_hasNoNonIdentityOp (c : Colour) (w : SwarmWing) :
    hasNonIdentityOp (identityTree c w) = false := by
  simp [hasNonIdentityOp, identityTree, treeOps, treeOpsList, identityOp]

private theorem hasNonIdentityOp_of_graftLeft {t u r : PlanarTree} {i : Nat}
    (ht : hasNonIdentityOp t = true) (hg : graftAt t i u = some r) :
    hasNonIdentityOp r = true := by
  simp only [hasNonIdentityOp, List.any_eq_true] at ht ⊢
  obtain ⟨op, hop, hnid⟩ := ht
  exact ⟨op, (mem_treeOps_graftAt hg).mpr (Or.inl hop), hnid⟩

private theorem hasNonIdentityOp_of_graftRight {t u r : PlanarTree} {i : Nat}
    (hu : hasNonIdentityOp u = true) (hg : graftAt t i u = some r) :
    hasNonIdentityOp r = true := by
  simp only [hasNonIdentityOp, List.any_eq_true] at hu ⊢
  obtain ⟨op, hop, hnid⟩ := hu
  exact ⟨op, (mem_treeOps_graftAt hg).mpr (Or.inr hop), hnid⟩

theorem gateIdeal_preserves_hasNonIdentityOp (seed : PlanarTree → Prop)
    (hseed : ∀ s, seed s → hasNonIdentityOp s = true)
    {t : PlanarTree} (ht : GateIdealGenerated seed t) :
    hasNonIdentityOp t = true := by
  induction ht with
  | ofSeed hs => exact hseed _ hs
  | graftLeft _ hg ih => exact hasNonIdentityOp_of_graftLeft ih hg
  | graftRight _ hg ih => exact hasNonIdentityOp_of_graftRight ih hg

/-- Identity Avoidance Theorem (`formal_operad_contract.md` §A4):
    whenever rejected seed occurrences contain at least one non-identity operation,
    `identityTree c w` stays outside `GateIdealGenerated seed` (preventing trivial collapse). -/
theorem identityTree_outside_gateIdeal (seed : PlanarTree → Prop)
    (hseed : ∀ s, seed s → hasNonIdentityOp s = true)
    (c : Colour) (w : SwarmWing) :
    ¬ GateIdealGenerated seed (identityTree c w) := by
  intro hid
  have htrue := gateIdeal_preserves_hasNonIdentityOp seed hseed hid
  rw [identityTree_hasNoNonIdentityOp] at htrue
  cases htrue

/-! ## Section 6: `ExplicitInputAction` (Finite Bijection Reindexing & Equivariance) -/

/-- Constructive finite bijection on `Fin n` mapping external slots to planar leaf indices. -/
structure InputPerm (n : Nat) where
  toFun    : Fin n → Fin n
  invFun   : Fin n → Fin n
  leftInv  : ∀ i : Fin n, invFun (toFun i) = i
  rightInv : ∀ j : Fin n, toFun (invFun j) = j

theorem InputPerm.ext {n : Nat} {p q : InputPerm n} (h : ∀ i, p.toFun i = q.toFun i) :
    p = q := by
  have hto : p.toFun = q.toFun := funext h
  have hinv : p.invFun = q.invFun := by
    funext j
    calc p.invFun j
        = q.invFun (q.toFun (p.invFun j)) := (q.leftInv _).symm
      _ = q.invFun (p.toFun (p.invFun j)) := by rw [hto]
      _ = q.invFun j := by rw [p.rightInv]
  cases p; cases q
  simp only at hto hinv
  subst hto; subst hinv
  rfl

def InputPerm.id (n : Nat) : InputPerm n :=
  { toFun := fun i => i
  , invFun := fun i => i
  , leftInv := fun _ => rfl
  , rightInv := fun _ => rfl }

def InputPerm.inv {n : Nat} (p : InputPerm n) : InputPerm n :=
  { toFun := p.invFun
  , invFun := p.toFun
  , leftInv := p.rightInv
  , rightInv := p.leftInv }

def InputPerm.comp {n : Nat} (p q : InputPerm n) : InputPerm n :=
  { toFun := fun i => p.toFun (q.toFun i)
  , invFun := fun j => q.invFun (p.invFun j)
  , leftInv := fun i => by simp [p.leftInv, q.leftInv]
  , rightInv := fun j => by simp [p.rightInv, q.rightInv] }

theorem InputPerm.id_comp {n : Nat} (p : InputPerm n) : (InputPerm.id n).comp p = p :=
  InputPerm.ext (fun _ => rfl)

theorem InputPerm.comp_id {n : Nat} (p : InputPerm n) : p.comp (InputPerm.id n) = p :=
  InputPerm.ext (fun _ => rfl)

theorem InputPerm.comp_assoc {n : Nat} (p q r : InputPerm n) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  InputPerm.ext (fun _ => rfl)

theorem InputPerm.inv_comp {n : Nat} (p : InputPerm n) : p.inv.comp p = InputPerm.id n :=
  InputPerm.ext p.leftInv

theorem InputPerm.comp_inv {n : Nat} (p : InputPerm n) : p.comp p.inv = InputPerm.id n :=
  InputPerm.ext p.rightInv

/-- Route externally supplied values into planar leaf positions using `p.invFun`. -/
def routeInputs {n : Nat} {α : Type} (p : InputPerm n) (ext : Fin n → α) : Fin n → α :=
  fun planar => ext (p.invFun planar)

theorem routeInputs_id {n : Nat} {α : Type} (ext : Fin n → α) :
    routeInputs (InputPerm.id n) ext = ext := rfl

theorem routeInputs_comp {n : Nat} {α : Type} (p q : InputPerm n) (ext : Fin n → α) :
    routeInputs (p.comp q) ext = routeInputs p (routeInputs q ext) := rfl

theorem routeInputs_lookup {n : Nat} {α : Type} (p : InputPerm n) (ext : Fin n → α) (i : Fin n) :
    routeInputs p ext (p.toFun i) = ext i := by
  simp [routeInputs, p.leftInv]

-- Elementary splice helpers for `graftPerm` on `m + 1` outer slots and `n` inner slots.
private def removeAt (s x : Nat) : Nat :=
  if x < s then x else x - 1

private def reinsertAt (s y : Nat) : Nat :=
  if y < s then y else y + 1

private def insertGap (s w z : Nat) : Nat :=
  if z < s then z else z + w

private def removeGap (s w z : Nat) : Nat :=
  if z < s then z else z - w

private theorem removeAt_lt {m s x : Nat} (_hs : s < m + 1) (hx : x < m + 1) (hne : x ≠ s) :
    removeAt s x < m := by
  unfold removeAt; split <;> omega

private theorem reinsertAt_lt {m s y : Nat} (_hs : s < m + 1) (hy : y < m) :
    reinsertAt s y < m + 1 := by
  unfold reinsertAt; split <;> omega

private theorem reinsertAt_ne {s y : Nat} : reinsertAt s y ≠ s := by
  unfold reinsertAt; split <;> omega

private theorem reinsertAt_removeAt {s x : Nat} (hne : x ≠ s) :
    reinsertAt s (removeAt s x) = x := by
  unfold reinsertAt removeAt
  by_cases h1 : x < s
  · simp [h1]
  · have hgt : s < x := by omega
    have h2 : ¬ (x - 1 < s) := by omega
    simp [h1, h2]
    omega

private theorem removeAt_reinsertAt {s y : Nat} :
    removeAt s (reinsertAt s y) = y := by
  unfold removeAt reinsertAt
  by_cases h1 : y < s
  · simp [h1]
  · have h2 : ¬ (y + 1 < s) := by omega
    simp [h1, h2]

private theorem insertGap_lt {m s w z : Nat} (_hs : s ≤ m) (hz : z < m) :
    insertGap s w z < m + w := by
  unfold insertGap; split <;> omega

private theorem removeGap_lt {m s w z : Nat} (hs : s ≤ m) (hz : z < m + w) (hnot : ¬ (s ≤ z ∧ z < s + w)) :
    removeGap s w z < m := by
  unfold removeGap
  by_cases hlt : z < s
  · simp [hlt]
    exact Nat.lt_of_lt_of_le hlt hs
  · simp [hlt]
    have hge : s ≤ z := Nat.le_of_not_lt hlt
    have hwle : s + w ≤ z := by
      by_cases hlt2 : z < s + w
      · exact False.elim (hnot ⟨hge, hlt2⟩)
      · exact Nat.le_of_not_lt hlt2
    have hw : w ≤ z := Nat.le_trans (Nat.le_add_left w s) hwle
    exact Nat.sub_lt_left_of_lt_add hw (Nat.add_comm m w ▸ hz)

private theorem insertGap_not_in_block {s w z : Nat} :
    ¬ (s ≤ insertGap s w z ∧ insertGap s w z < s + w) := by
  unfold insertGap; split <;> omega

private theorem removeGap_insertGap {s w z : Nat} :
    removeGap s w (insertGap s w z) = z := by
  unfold removeGap insertGap
  by_cases h1 : z < s
  · simp [h1]
  · have h2 : ¬ (z + w < s) := by omega
    simp [h1, h2]

private theorem insertGap_removeGap {s w z : Nat} (hnot : ¬ (s ≤ z ∧ z < s + w)) :
    insertGap s w (removeGap s w z) = z := by
  unfold insertGap removeGap
  by_cases h1 : z < s
  · simp [h1]
  · have hge : s + w ≤ z := by
      by_cases hlt2 : z < s + w
      · exact False.elim (hnot ⟨Nat.le_of_not_lt h1, hlt2⟩)
      · exact Nat.le_of_not_lt hlt2
    clear hnot
    have h2 : ¬ (z - w < s) := by omega
    simp [h1, h2]
    omega

private def graftPermFun {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n) (extSlot : Fin (m + 1))
    (k : Fin (m + n)) : Fin (m + n) :=
  let planarSlot := (pOuter.toFun extSlot).val
  if hk : extSlot.val ≤ k.val ∧ k.val < extSlot.val + n then
    let j : Fin n := ⟨k.val - extSlot.val, by omega⟩
    let q := (pInner.toFun j).val
    ⟨planarSlot + q, by have hps := (pOuter.toFun extSlot).isLt; have hq := (pInner.toFun j).isLt; omega⟩
  else
    let eVal := reinsertAt extSlot.val (removeGap extSlot.val n k.val)
    have heLt : eVal < m + 1 :=
      reinsertAt_lt extSlot.isLt (removeGap_lt (Nat.le_of_lt_succ extSlot.isLt) k.isLt hk)
    let e : Fin (m + 1) := ⟨eVal, heLt⟩
    have heNe : e ≠ extSlot := fun h =>
      reinsertAt_ne (congrArg Fin.val h)
    let p := pOuter.toFun e
    have hpNe : p.val ≠ planarSlot := fun h =>
      heNe ((pOuter.leftInv e).symm.trans ((congrArg pOuter.invFun (Fin.ext h)).trans (pOuter.leftInv extSlot)))
    let res := insertGap planarSlot n (removeAt planarSlot p.val)
    have hres : res < m + n :=
      insertGap_lt (Nat.le_of_lt_succ (pOuter.toFun extSlot).isLt)
        (removeAt_lt (pOuter.toFun extSlot).isLt p.isLt hpNe)
    ⟨res, hres⟩

private def graftPermInvFun {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n) (extSlot : Fin (m + 1))
    (r : Fin (m + n)) : Fin (m + n) :=
  let planarSlot := (pOuter.toFun extSlot).val
  if hr : planarSlot ≤ r.val ∧ r.val < planarSlot + n then
    let q : Fin n := ⟨r.val - planarSlot, by omega⟩
    let j := (pInner.invFun q).val
    ⟨extSlot.val + j, by have hes := extSlot.isLt; have hj := (pInner.invFun q).isLt; omega⟩
  else
    let pVal := reinsertAt planarSlot (removeGap planarSlot n r.val)
    have hpLt : pVal < m + 1 :=
      reinsertAt_lt (pOuter.toFun extSlot).isLt
        (removeGap_lt (Nat.le_of_lt_succ (pOuter.toFun extSlot).isLt) r.isLt hr)
    let p : Fin (m + 1) := ⟨pVal, hpLt⟩
    have hpNe : p ≠ pOuter.toFun extSlot := fun h =>
      reinsertAt_ne (congrArg Fin.val h)
    let e := pOuter.invFun p
    have heNe : e.val ≠ extSlot.val := fun h =>
      hpNe ((pOuter.rightInv p).symm.trans (congrArg pOuter.toFun (Fin.ext h)))
    let res := insertGap extSlot.val n (removeAt extSlot.val e.val)
    have hres : res < m + n :=
      insertGap_lt (Nat.le_of_lt_succ extSlot.isLt)
        (removeAt_lt extSlot.isLt e.isLt heNe)
    ⟨res, hres⟩

private theorem graftPerm_leftInv {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n) (extSlot : Fin (m + 1))
    (k : Fin (m + n)) :
    graftPermInvFun pOuter pInner extSlot (graftPermFun pOuter pInner extSlot k) = k := by
  unfold graftPermFun
  dsimp only
  split
  · rename_i hk
    have hps : (pOuter.toFun extSlot).val ≤ (pOuter.toFun extSlot).val + (pInner.toFun ⟨k.val - extSlot.val, by omega⟩).val ∧
               (pOuter.toFun extSlot).val + (pInner.toFun ⟨k.val - extSlot.val, by omega⟩).val < (pOuter.toFun extSlot).val + n :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (pInner.toFun ⟨k.val - extSlot.val, by omega⟩).isLt _⟩
    unfold graftPermInvFun
    dsimp only
    rw [dif_pos hps]
    apply Fin.ext
    dsimp only
    have hsub : (pOuter.toFun extSlot).val + (pInner.toFun ⟨k.val - extSlot.val, by omega⟩).val - (pOuter.toFun extSlot).val =
                (pInner.toFun ⟨k.val - extSlot.val, by omega⟩).val := by omega
    have hqfin : (⟨(pOuter.toFun extSlot).val + (pInner.toFun ⟨k.val - extSlot.val, by omega⟩).val - (pOuter.toFun extSlot).val, by omega⟩ : Fin n) =
                 pInner.toFun ⟨k.val - extSlot.val, by omega⟩ := Fin.ext hsub
    rw [hqfin, pInner.leftInv]
    dsimp only
    omega
  · rename_i hnotk
    have heLt : reinsertAt extSlot.val (removeGap extSlot.val n k.val) < m + 1 :=
      reinsertAt_lt extSlot.isLt (removeGap_lt (Nat.le_of_lt_succ extSlot.isLt) k.isLt hnotk)
    let e : Fin (m + 1) := ⟨reinsertAt extSlot.val (removeGap extSlot.val n k.val), heLt⟩
    have heNe : e ≠ extSlot := fun h => reinsertAt_ne (congrArg Fin.val h)
    have hpNe : (pOuter.toFun e).val ≠ (pOuter.toFun extSlot).val :=
      fun h => heNe ((pOuter.leftInv e).symm.trans ((congrArg pOuter.invFun (Fin.ext h)).trans (pOuter.leftInv extSlot)))
    have hnotr : ¬ ((pOuter.toFun extSlot).val ≤ insertGap (pOuter.toFun extSlot).val n (removeAt (pOuter.toFun extSlot).val (pOuter.toFun e).val) ∧
                    insertGap (pOuter.toFun extSlot).val n (removeAt (pOuter.toFun extSlot).val (pOuter.toFun e).val) < (pOuter.toFun extSlot).val + n) :=
      insertGap_not_in_block
    unfold graftPermInvFun
    dsimp only
    rw [dif_neg hnotr]
    apply Fin.ext
    dsimp only
    have hfin :
        (⟨reinsertAt (pOuter.toFun extSlot).val
            (removeGap (pOuter.toFun extSlot).val n
              (insertGap (pOuter.toFun extSlot).val n (removeAt (pOuter.toFun extSlot).val (pOuter.toFun e).val))),
          reinsertAt_lt (pOuter.toFun extSlot).isLt
            (removeGap_lt (Nat.le_of_lt_succ (pOuter.toFun extSlot).isLt)
              (insertGap_lt (Nat.le_of_lt_succ (pOuter.toFun extSlot).isLt)
                (removeAt_lt (pOuter.toFun extSlot).isLt (pOuter.toFun e).isLt hpNe)) hnotr)⟩ : Fin (m + 1)) =
        pOuter.toFun e := by
      apply Fin.ext
      dsimp only
      rw [removeGap_insertGap, reinsertAt_removeAt hpNe]
    rw [hfin, pOuter.leftInv]
    rw [removeAt_reinsertAt, insertGap_removeGap hnotk]

private theorem graftPerm_rightInv {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n) (extSlot : Fin (m + 1))
    (r : Fin (m + n)) :
    graftPermFun pOuter pInner extSlot (graftPermInvFun pOuter pInner extSlot r) = r := by
  unfold graftPermInvFun
  dsimp only
  split
  · rename_i hr
    have hk : extSlot.val ≤ extSlot.val + (pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩).val ∧
              extSlot.val + (pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩).val < extSlot.val + n :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩).isLt _⟩
    unfold graftPermFun
    dsimp only
    rw [dif_pos hk]
    apply Fin.ext
    dsimp only
    have hsub : extSlot.val + (pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩).val - extSlot.val =
                (pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩).val := by omega
    have hjfin : (⟨extSlot.val + (pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩).val - extSlot.val, by omega⟩ : Fin n) =
                 pInner.invFun ⟨r.val - (pOuter.toFun extSlot).val, by omega⟩ := Fin.ext hsub
    rw [hjfin, pInner.rightInv]
    dsimp only
    omega
  · rename_i hnotr
    have hpLt : reinsertAt (pOuter.toFun extSlot).val (removeGap (pOuter.toFun extSlot).val n r.val) < m + 1 :=
      reinsertAt_lt (pOuter.toFun extSlot).isLt
        (removeGap_lt (Nat.le_of_lt_succ (pOuter.toFun extSlot).isLt) r.isLt hnotr)
    let p : Fin (m + 1) := ⟨reinsertAt (pOuter.toFun extSlot).val (removeGap (pOuter.toFun extSlot).val n r.val), hpLt⟩
    have hpNe : p ≠ pOuter.toFun extSlot := fun h => reinsertAt_ne (congrArg Fin.val h)
    have heNe : (pOuter.invFun p).val ≠ extSlot.val :=
      fun h => hpNe ((pOuter.rightInv p).symm.trans (congrArg pOuter.toFun (Fin.ext h)))
    have hnotk : ¬ (extSlot.val ≤ insertGap extSlot.val n (removeAt extSlot.val (pOuter.invFun p).val) ∧
                    insertGap extSlot.val n (removeAt extSlot.val (pOuter.invFun p).val) < extSlot.val + n) :=
      insertGap_not_in_block
    unfold graftPermFun
    dsimp only
    rw [dif_neg hnotk]
    apply Fin.ext
    dsimp only
    have hfin :
        (⟨reinsertAt extSlot.val
            (removeGap extSlot.val n
              (insertGap extSlot.val n (removeAt extSlot.val (pOuter.invFun p).val))),
          reinsertAt_lt extSlot.isLt
            (removeGap_lt (Nat.le_of_lt_succ extSlot.isLt)
              (insertGap_lt (Nat.le_of_lt_succ extSlot.isLt)
                (removeAt_lt extSlot.isLt (pOuter.invFun p).isLt heNe)) hnotk)⟩ : Fin (m + 1)) =
        pOuter.invFun p := by
      apply Fin.ext
      dsimp only
      rw [removeGap_insertGap, reinsertAt_removeAt heNe]
    rw [hfin, pOuter.rightInv]
    rw [removeAt_reinsertAt, insertGap_removeGap hnotr]

/-- Composite input permutation produced by substituting `pInner` into `pOuter` at `extSlot`. -/
def graftPerm {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n) (extSlot : Fin (m + 1)) :
    InputPerm (m + n) :=
  { toFun := graftPermFun pOuter pInner extSlot
  , invFun := graftPermInvFun pOuter pInner extSlot
  , leftInv := graftPerm_leftInv pOuter pInner extSlot
  , rightInv := graftPerm_rightInv pOuter pInner extSlot }

/-- Inner-slot equivariance of `graftPerm`: external slot `extSlot + j` maps to
    `pOuter(extSlot) + pInner(j)` in planar order. -/
theorem graftPerm_inner_slot {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n)
    (extSlot : Fin (m + 1)) (j : Fin n) :
    ((graftPerm pOuter pInner extSlot).toFun
      ⟨extSlot.val + j.val, by have := extSlot.isLt; have := j.isLt; omega⟩).val =
    (pOuter.toFun extSlot).val + (pInner.toFun j).val := by
  unfold graftPerm graftPermFun
  dsimp only
  have hk : extSlot.val ≤ extSlot.val + j.val ∧ extSlot.val + j.val < extSlot.val + n :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  rw [dif_pos hk]
  dsimp only
  have hsub : (⟨extSlot.val + j.val - extSlot.val, by omega⟩ : Fin n) = j := by
    apply Fin.ext; dsimp only; omega
  rw [hsub]

/-- Outer-prefix equivariance of `graftPerm`: for `k < extSlot`, the planar slot is
    shifted cleanly around `pOuter(extSlot)`. -/
theorem graftPerm_outer_prefix {m n : Nat}
    (pOuter : InputPerm (m + 1)) (pInner : InputPerm n)
    (extSlot : Fin (m + 1)) (k : Nat) (hk : k < extSlot.val) :
    ((graftPerm pOuter pInner extSlot).toFun ⟨k, by have := extSlot.isLt; omega⟩).val =
      let p := (pOuter.toFun ⟨k, by have := extSlot.isLt; omega⟩).val
      if p < (pOuter.toFun extSlot).val then p else p - 1 + n := by
  unfold graftPerm graftPermFun
  dsimp only
  have hnot : ¬ (extSlot.val ≤ k ∧ k < extSlot.val + n) := by omega
  rw [dif_neg hnot]
  dsimp only
  have hr : reinsertAt extSlot.val (removeGap extSlot.val n k) = k := by
    unfold removeGap reinsertAt
    by_cases h1 : k < extSlot.val
    · simp [h1]
    · omega
  have hfin : (⟨reinsertAt extSlot.val (removeGap extSlot.val n k),
      reinsertAt_lt extSlot.isLt
        (removeGap_lt (Nat.le_of_lt_succ extSlot.isLt) (by have := extSlot.isLt; omega) hnot)⟩ : Fin (m + 1)) =
      ⟨k, by have := extSlot.isLt; omega⟩ := Fin.ext hr
  rw [hfin]
  unfold insertGap removeAt
  by_cases hp : (pOuter.toFun ⟨k, by have := extSlot.isLt; omega⟩).val < (pOuter.toFun extSlot).val
  · simp [hp]
  · have hne : (pOuter.toFun ⟨k, by have := extSlot.isLt; omega⟩).val ≠ (pOuter.toFun extSlot).val := by
      intro heq
      have hkeq := (pOuter.leftInv ⟨k, by have := extSlot.isLt; omega⟩).symm.trans
        ((congrArg pOuter.invFun (Fin.ext heq)).trans (pOuter.leftInv extSlot))
      have hkval := congrArg Fin.val hkeq
      dsimp only at hkval
      omega
    have hnot2 : ¬ ((pOuter.toFun ⟨k, by have := extSlot.isLt; omega⟩).val - 1 < (pOuter.toFun extSlot).val) := by
      omega
    simp [hp, hnot2]

/-- A checked planar tree paired with an explicit `InputPerm` on its open leaves. -/
structure ReindexedTree where
  planar : PlanarTree
  perm   : InputPerm (leaves planar).length

/-- External input leaf colour at external slot `k`. -/
def ReindexedTree.externalColour (t : ReindexedTree) (k : Fin (leaves t.planar).length) : Colour :=
  (leaves t.planar)[(t.perm.toFun k).val]

private def castInputPerm {a b : Nat} (h : a = b) (p : InputPerm a) : InputPerm b :=
  h ▸ p

private theorem castInputPerm_toFun {a b : Nat} (h : a = b) (p : InputPerm a) (i : Fin a) :
    ((castInputPerm h p).toFun ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h⟩).val = (p.toFun i).val := by
  subst h
  rfl

private def graftReindexedCore
    (tPlanar : PlanarTree) (m : Nat) (hm : (leaves tPlanar).length = Nat.succ m)
    (tPerm : InputPerm (leaves tPlanar).length)
    (extSlot : Fin (leaves tPlanar).length) (u : ReindexedTree) :
    Option ReindexedTree :=
  let extSlot' : Fin (m + 1) := ⟨extSlot.val, Nat.lt_of_lt_of_eq extSlot.isLt hm⟩
  let pOuter' : InputPerm (m + 1) := castInputPerm hm tPerm
  let planarSlot := (pOuter'.toFun extSlot').val
  match hg : graftAt tPlanar planarSlot u.planar with
  | none => none
  | some r =>
    have hlen : m + (leaves u.planar).length = (leaves r).length := by
      have h := graftAt_leaves_length hg
      omega
    some { planar := r, perm := castInputPerm hlen (graftPerm pOuter' u.perm extSlot') }

/-- Graft `u` into `t` at external slot `extSlot`, routing to planar slot `t.perm.toFun extSlot`
    and returning a new `ReindexedTree` with composite `graftPerm`. -/
def graftReindexed (t : ReindexedTree) (extSlot : Fin (leaves t.planar).length) (u : ReindexedTree) :
    Option ReindexedTree :=
  match hm : (leaves t.planar).length with
  | 0 => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq extSlot.isLt hm))
  | Nat.succ m => graftReindexedCore t.planar m hm t.perm extSlot u

/-- Equivariance & typing theorem for `graftReindexed`:
    grafting at external slot `extSlot` corresponds to planar `graftAt` at `t.perm.toFun extSlot`,
    preserves `WellTyped` and `treeOutput`, and preserves exact boundary leaf count. -/
theorem graftReindexed_equivariant_and_wellTyped
    (t u r : ReindexedTree) (extSlot : Fin (leaves t.planar).length)
    (ht : WellTyped t.planar) (hu : WellTyped u.planar)
    (hg : graftReindexed t extSlot u = some r) :
    graftAt t.planar (t.perm.toFun extSlot).val u.planar = some r.planar ∧
    WellTyped r.planar ∧
    treeOutput r.planar = treeOutput t.planar ∧
    (leaves r.planar).length = (leaves t.planar).length - 1 + (leaves u.planar).length := by
  unfold graftReindexed at hg
  split at hg
  · rename_i hm
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq extSlot.isLt hm))
  · rename_i m hm
    unfold graftReindexedCore at hg
    dsimp only at hg
    split at hg
    · cases hg
    · rename_i rPlanar hga
      simp only [Option.some.injEq] at hg
      subst hg
      have hslotEq := castInputPerm_toFun hm t.perm extSlot
      rw [hslotEq] at hga
      have hwt := graftAt_wellTyped ht hu hga
      have hout := graftAt_output hga
      have hlen := graftAt_leaves_length hga
      dsimp only
      refine ⟨hga, hwt, hout, by omega⟩

/-- Nested `i + j` slot law for `ReindexedTree`: grafting `u` at `i` then `v` at `j`
    corresponds to sequential planar grafting at `p(i) + q(j)`. -/
theorem graftReindexed_seq_assoc_planar
    (t u v tu uv : ReindexedTree)
    (i : Fin (leaves t.planar).length) (j : Fin (leaves u.planar).length)
    (ht : WellTyped t.planar) (hu : WellTyped u.planar) (hv : WellTyped v.planar)
    (htu : graftReindexed t i u = some tu)
    (huv : graftReindexed u j v = some uv) :
    graftAt tu.planar ((t.perm.toFun i).val + (u.perm.toFun j).val) v.planar =
      graftAt t.planar (t.perm.toFun i).val uv.planar := by
  have h1 := (graftReindexed_equivariant_and_wellTyped t u tu i ht hu htu).1
  have h2 := (graftReindexed_equivariant_and_wellTyped u v uv j hu hv huv).1
  exact graftAt_seq_assoc t.planar u.planar v.planar tu.planar uv.planar
    (t.perm.toFun i).val (u.perm.toFun j).val h1 h2

/-- Disjoint `k + arity - 1` slot law for `ReindexedTree`: when planar slots satisfy
    `p(i) < p(k)`, parallel grafting shifts `p(k)` by `(leaves u.planar).length - 1`. -/
theorem graftReindexed_par_assoc_planar
    (t u v tu tv : ReindexedTree)
    (i k : Fin (leaves t.planar).length)
    (hik : (t.perm.toFun i).val < (t.perm.toFun k).val)
    (ht : WellTyped t.planar) (hu : WellTyped u.planar) (hv : WellTyped v.planar)
    (htu : graftReindexed t i u = some tu)
    (htv : graftReindexed t k v = some tv) :
    graftAt tu.planar ((t.perm.toFun k).val + (leaves u.planar).length - 1) v.planar =
      graftAt tv.planar (t.perm.toFun i).val u.planar := by
  have h1 := (graftReindexed_equivariant_and_wellTyped t u tu i ht hu htu).1
  have h2 := (graftReindexed_equivariant_and_wellTyped t v tv k ht hv htv).1
  exact graftAt_par_assoc t.planar u.planar v.planar
    (t.perm.toFun i).val (t.perm.toFun k).val hik h1 h2

/-- Concrete reindexing witness matching `[2, 0, 1]` from `formal_operad_contract.md`:
    external values `[a, b, c]` reach planar leaves as `[b, c, a]`. -/
def perm201 : InputPerm 3 :=
  { toFun := fun i => match i.val with
      | 0 => ⟨2, by decide⟩
      | 1 => ⟨0, by decide⟩
      | _ => ⟨1, by decide⟩
  , invFun := fun j => match j.val with
      | 0 => ⟨1, by decide⟩
      | 1 => ⟨2, by decide⟩
      | _ => ⟨0, by decide⟩
  , leftInv := fun i => by
      rcases i with ⟨i, hi⟩
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => omega
  , rightInv := fun j => by
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => omega }

theorem perm201_routes_abc :
    let ext : Fin 3 → String := fun i => match i.val with | 0 => "a" | 1 => "b" | _ => "c"
    routeInputs perm201 ext ⟨0, by decide⟩ = "b" ∧
    routeInputs perm201 ext ⟨1, by decide⟩ = "c" ∧
    routeInputs perm201 ext ⟨2, by decide⟩ = "a" := by
  decide

/-! ## Section 7: `DemandStep` & `HostStep` (`AuthorityEffect.none`) -/

inductive Move where
  | discharge : Move
  | build     : Move
  | enlarge   : Move
  | refuse    : Move
  deriving Repr, DecidableEq

inductive Change where
  | identify        : Change
  | removeAssertion : Change
  | addTerm         : Change
  | addAssertion    : Change
  | addXrx          : Change
  deriving Repr, DecidableEq

inductive HostCtor where
  | discharge : HostCtor
  | build     : HostCtor
  | enlarge   : HostCtor
  | refuse    : HostCtor
  | xrx       : HostCtor
  deriving Repr, DecidableEq

/-- Witness tower demand step `s - d + b` on `Int`. -/
def demandStep (s d b : Int) : Int :=
  s - d + b

private theorem add_discharge_back (s d b : Int) : (s - d + b) + d = s + b := by
  calc (s - d + b) + d
      = s - d + (b + d) := Int.add_assoc (s - d) b d
    _ = s - d + (d + b) := by rw [Int.add_comm b d]
    _ = s - d + d + b   := (Int.add_assoc (s - d) d b).symm
    _ = s + b           := by rw [Int.sub_add_cancel s d]

theorem demandStep_eq_prior_iff (s d b : Int) : demandStep s d b = s ↔ d = b := by
  unfold demandStep
  constructor
  · intro h
    have hsum : (s - d + b) + d = s + d := congrArg (fun x => x + d) h
    rw [add_discharge_back s d b] at hsum
    exact (Int.add_left_cancel hsum).symm
  · intro h
    rw [h]
    exact Int.sub_add_cancel s b

def changeIsXrx : Option Change → Bool
  | some .addXrx => true
  | _            => false

def demandAfterMove (m : Move) (s d b : Int) : Int :=
  match m with
  | .discharge => demandStep s d b
  | .build     => demandStep s d b
  | .enlarge   => s
  | .refuse    => s

def demandAfterChange (m : Move) (ch : Option Change) (s d b : Int) : Int :=
  if changeIsXrx ch then s else demandAfterMove m s d b

structure StepTerms where
  priorDemand : Int
  discharged  : Int
  born        : Int
  deriving Repr, DecidableEq

def StepTerms.toTerms (_st : StepTerms) : Terms :=
  { holdsOn := ["demand_step_s_minus_d_plus_b", "add_xrx_refused"] }

/-- Two-variant host authority tag used strictly to index `HostStep` so
    `HostStep .kernelCertified` is uninhabited (`no_kernel_host`). -/
inductive HostAuthorityTag where
  | none            : HostAuthorityTag
  | kernelCertified : HostAuthorityTag
  deriving Repr, DecidableEq

/-- One-constructor host step indexed strictly by `HostAuthorityTag.none`. -/
inductive HostStep : HostAuthorityTag → Type where
  | mk
      (move          : Move)
      (change        : Option Change)
      (demandAfter   : Int)
      (passedLocally : Bool)
      (holdsJointly  : Bool)
      (actuallyRan   : Bool) :
      HostStep HostAuthorityTag.none

def HostStep.move {eff : HostAuthorityTag} : HostStep eff → Move
  | .mk m _ _ _ _ _ => m

def HostStep.change {eff : HostAuthorityTag} : HostStep eff → Option Change
  | .mk _ c _ _ _ _ => c

def HostStep.demandAfter {eff : HostAuthorityTag} : HostStep eff → Int
  | .mk _ _ d _ _ _ => d

def HostStep.receipt {eff : HostAuthorityTag} : HostStep eff → StepTerms → Receipt
  | .mk _ _ _ _ _ _, st => mkReceipt 0 st.toTerms st.toTerms

def dischargeHost (s d b : Int) : HostStep HostAuthorityTag.none :=
  .mk .discharge none (demandAfterChange .discharge none s d b) true false true

def buildHost (s d b : Int) : HostStep HostAuthorityTag.none :=
  .mk .build (some .addTerm) (demandAfterChange .build (some .addTerm) s d b) true false false

def enlargeHost (s d b : Int) : HostStep HostAuthorityTag.none :=
  .mk .enlarge none (demandAfterChange .enlarge none s d b) true false false

def refuseHost (s d b : Int) : HostStep HostAuthorityTag.none :=
  .mk .refuse none (demandAfterChange .refuse none s d b) false false false

def xrxHost (s d b : Int) : HostStep HostAuthorityTag.none :=
  .mk .refuse (some .addXrx) (demandAfterChange .refuse (some .addXrx) s d b) false false false

def runHost (c : HostCtor) (s d b : Int) : HostStep HostAuthorityTag.none :=
  match c with
  | .discharge => dischargeHost s d b
  | .build     => buildHost s d b
  | .enlarge   => enlargeHost s d b
  | .refuse    => refuseHost s d b
  | .xrx       => xrxHost s d b

theorem host_effect_is_none {eff : HostAuthorityTag} (s : HostStep eff) :
    eff = HostAuthorityTag.none := by
  cases s; rfl

theorem no_kernel_host (s : HostStep HostAuthorityTag.kernelCertified) : False := by
  nomatch s

theorem xrx_host_keeps_demand (s d b : Int) : (xrxHost s d b).demandAfter = s := rfl

theorem build_host_writes_step (s d b : Int) :
    (buildHost s d b).demandAfter = demandStep s d b := rfl

theorem xrx_host_differs_from_build (s d b : Int) (h : d ≠ b) :
    (xrxHost s d b).demandAfter ≠ (buildHost s d b).demandAfter := by
  intro same
  exact h ((demandStep_eq_prior_iff s d b).mp same.symm)

def stepHoldsOn (st : StepTerms) {eff : HostAuthorityTag} (step : HostStep eff) : Prop :=
  eff = HostAuthorityTag.none ∧
  (step.receipt st).authorityEffect = AuthorityEffect.none ∧
  (step.receipt st).authorizedBy = AuthorizedBy.none ∧
  step.demandAfter = demandAfterChange step.move step.change st.priorDemand st.discharged st.born

theorem runHost_holds_on (c : HostCtor) (s d b : Int) :
    stepHoldsOn { priorDemand := s, discharged := d, born := b } (runHost c s d b) := by
  cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩

end OmegaEngine.Moscow.Operads.WolandSwarm
