/-!
# Authorization machines: direct machine, token code, tape control, transitions, replay

Core-only Lean 4.33 reconstruction of TFQM revision
`fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`, files
`lean4/AuthIncompleteness/DirectTM.lean`, `lean4/AuthIncompleteness/TokenCode.lean`,
`lean4/AuthIncompleteness/TapeControl.lean`, `lean4/AuthIncompleteness/TapeTransition.lean`,
`lean4/AuthIncompleteness/Replay.lean` (legacy: Lean 4.35 with Mathlib, although these five
files use no Mathlib lemma), and of `atlas/090_computation_complexity_pvnp/computation_proofs.md`
sections 3.3 items 3 and 4, 3.4 items 1, 3 and 4, and 3.5.

Layer: operational specification (a direct finite-rule machine with a fuel-bounded evaluator,
a finite token grammar with encoder and decoder, a four-configuration transition table, a
finite replay verifier) with structural obstructions on finite carriers (control-only and
unread reports cannot decide a content contract). No performed witnessing. The direct machine
is not shown to be Turing complete, no fixed interpreter is encoded, and no halting, Rice or
P versus NP statement is made. Replay equality is structural equality, not a digest.

What the module states.
* Direct machine (namespace `DirectTM`): one step returns `halted` iff the state is the halt
  state (`step_halted_iff_declared_halt`); then execution returns `halted` at every fuel
  (`execute_halted_of_declared_halt`); fixtures for writing, stuck, fuel exhaustion; a halted
  result receives different values from two supplied policies.
* Token code (namespace `TokenCode`): decode after encode is the identity on tape symbols,
  moves, rule lists and machines; the decoder rejects the empty list, a truncated frame, an
  invalid symbol tag and an invalid move tag (four fixture evaluations); new: the encoder is
  injective (`encodeMachine_injective`) and every encoded machine has length 1 + 5 * rules.
* Tape control (namespace `TapeControl`): control-only and unread reports cannot decide the
  content contract; the same read token receives opposite verdicts from two adapters; halt
  receives different values from two policies.
* Transitions (namespace `TapeTransition`): the table preserves the clean-terminal contract
  and not the marked-cell contract; the identity report is adequate for the marked-cell
  contract and the control report is not.
* Replay (namespace `Replay`): a `replayed` status implies the observed submission is the bound
  one; substitution and self-pass fixtures; verification does not select terminal policy;
  new: verification ignores the `selfPass` field for every root and submission
  (`verify_ignores_selfPass`), and a freshly issued receipt replays its own submission for
  every root (`issued_receipt_replays_own_submission`).

Admissions, by name: Lean core host; `Nat` tokens, `Int` head positions and total tapes
`Int → TapeSymbol`; the rule lists, halt states, contracts, adapters, policies, trust roots and
submissions of the fixtures are declared model inputs; left-biased rule lookup; fuel bound.
No minimum or lower bound is claimed.

Differences from the legacy statements.
* Legacy `simp` proofs were replaced by case analysis, `rfl` or `noConfusion`, except four
  `simp only` calls (in `execute_halted_of_declared_halt`, `decodeRules_encodeRules` and
  `decodeMachine_encodeMachine`); axioms were checked (`propext` only). Statements are
  unchanged except where marked new and except
  `full_configuration_report_admits_marked_cell_decider`, which is restated (see its
  docstring). `DeclaredHalt`, `execute`, `decodeRules` and `verify` are the legacy definitions.
* `blank_symbol_is_not_option_absence` is carried from the legacy but is Option constructor
  disjointness (`some x ≠ none`) with no model content.
* Many legacy theorems are fixture evaluations (closed by `rfl`); they are kept and marked
  "fixture evaluation". The atlas proof of `execute_halted_of_declared_halt` says "induct on
  the fuel"; a case split suffices because both branches test the halt state first.
-/
set_option autoImplicit false

namespace OmegaCodex.Computation.AuthorizationMachines

/-! ## Direct finite-rule machine (legacy `DirectTM.lean`) -/

namespace DirectTM

inductive TapeSymbol where
  | blank
  | marked
  deriving DecidableEq, Repr

inductive Move where
  | left
  | right
  | stay
  deriving DecidableEq, Repr

/-- One finite transition-table row. -/
structure Rule where
  state : Nat
  scanned : TapeSymbol
  nextState : Nat
  write : TapeSymbol
  move : Move
  deriving DecidableEq, Repr

/-- A total tape: a declared symbol at every integer position. -/
abbrev Tape := Int → TapeSymbol

structure Configuration where
  state : Nat
  head : Int
  tape : Tape

/-- A designated halt state plus a finite rule list; order is part of the semantics. -/
structure Machine where
  haltState : Nat
  rules : List Rule

/-- Syntactic halt, missing rule, fuel boundary. None is an authorization outcome. -/
inductive StepResult where
  | next (configuration : Configuration)
  | halted
  | stuck
  | fuelExhausted (configuration : Configuration)

def tapeSymbolEq (left right : TapeSymbol) : Bool :=
  match left, right with
  | .blank, .blank => true
  | .marked, .marked => true
  | _, _ => false

def Rule.matches (rule : Rule) (configuration : Configuration) : Bool :=
  (rule.state == configuration.state) &&
    tapeSymbolEq rule.scanned (configuration.tape configuration.head)

/-- Left-biased lookup. -/
def lookup (machine : Machine) (configuration : Configuration) : Option Rule :=
  machine.rules.find? (fun rule => rule.matches configuration)

def writeAt (tape : Tape) (position : Int) (symbol : TapeSymbol) : Tape :=
  fun index => if index = position then symbol else tape index

def applyMove (move : Move) (head : Int) : Int :=
  match move with
  | .left => head - 1
  | .right => head + 1
  | .stay => head

def applyRule (rule : Rule) (configuration : Configuration) : Configuration where
  state := rule.nextState
  head := applyMove rule.move configuration.head
  tape := writeAt configuration.tape configuration.head rule.write

def isDeclaredHalt (machine : Machine) (configuration : Configuration) : Bool :=
  configuration.state == machine.haltState

/-- The whole syntactic meaning of a declared halt. -/
def DeclaredHalt (machine : Machine) (configuration : Configuration) : Prop :=
  isDeclaredHalt machine configuration = true

def step (machine : Machine) (configuration : Configuration) : StepResult :=
  match isDeclaredHalt machine configuration with
  | true => .halted
  | false =>
    match lookup machine configuration with
    | none => .stuck
    | some rule => .next (applyRule rule configuration)

/-- Evaluate for at most `fuel` transitions. Fuel exhaustion is not non-halting. -/
def execute (machine : Machine) : Nat → Configuration → StepResult
  | 0, configuration =>
    match isDeclaredHalt machine configuration with
    | true => .halted
    | false => .fuelExhausted configuration
  | fuel + 1, configuration =>
    match step machine configuration with
    | .next nextConfiguration => execute machine fuel nextConfiguration
    | .halted => .halted
    | .stuck => .stuck
    | .fuelExhausted boundedConfiguration => .fuelExhausted boundedConfiguration

/-- A terminal policy is extra supplied structure over an operational result. -/
structure TerminalPolicy where
  decide : StepResult → Bool

def acceptHalted : TerminalPolicy where
  decide := fun result =>
    match result with
    | .halted => true
    | _ => false

def leaveAllOpen : TerminalPolicy where
  decide := fun _ => false

def blankTape : Tape := fun _ => .blank

def initialConfiguration : Configuration where
  state := 0
  head := 0
  tape := blankTape

def writeAndHaltRule : Rule where
  state := 0
  scanned := .blank
  nextState := 1
  write := .marked
  move := .stay

def writeAndHaltMachine : Machine where
  haltState := 1
  rules := [writeAndHaltRule]

def stuckMachine : Machine where
  haltState := 1
  rules := []

def loopingRule : Rule where
  state := 0
  scanned := .blank
  nextState := 0
  write := .blank
  move := .stay

def loopingMachine : Machine where
  haltState := 1
  rules := [loopingRule]

/-- Option constructor disjointness (`some x ≠ none` for every `x`); no model content. Kept
    only because the legacy states it. -/
theorem blank_symbol_is_not_option_absence :
    (some TapeSymbol.blank : Option TapeSymbol) ≠ none := by
  intro impossible
  cases impossible

/-- One step is `halted` exactly at a declared halt. -/
theorem step_halted_iff_declared_halt
    (machine : Machine) (configuration : Configuration) :
    step machine configuration = .halted ↔ DeclaredHalt machine configuration := by
  unfold step DeclaredHalt
  cases isDeclaredHalt machine configuration with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false =>
    constructor
    · intro h
      cases hl : lookup machine configuration with
      | none =>
        rw [hl] at h
        change StepResult.stuck = StepResult.halted at h
        exact StepResult.noConfusion h
      | some rule =>
        rw [hl] at h
        change StepResult.next (applyRule rule configuration) = StepResult.halted at h
        exact StepResult.noConfusion h
    · intro h
      exact Bool.noConfusion h

/-- At a declared halt the bounded evaluator returns `halted` at every fuel. -/
theorem execute_halted_of_declared_halt
    (machine : Machine) (fuel : Nat) (configuration : Configuration)
    (halted : DeclaredHalt machine configuration) :
    execute machine fuel configuration = .halted := by
  have hstep : step machine configuration = .halted :=
    (step_halted_iff_declared_halt machine configuration).mpr halted
  unfold DeclaredHalt at halted
  cases fuel with
  | zero => simp only [execute, halted]
  | succ fuel => simp only [execute, hstep]

/-- Fixture evaluation. -/
theorem write_and_halt_transition_writes_mark :
    (applyRule writeAndHaltRule initialConfiguration).tape 0 = TapeSymbol.marked := rfl

/-- Fixture evaluation. -/
theorem write_and_halt_transition_reaches_declared_halt :
    DeclaredHalt writeAndHaltMachine (applyRule writeAndHaltRule initialConfiguration) := rfl

/-- Fixture evaluation: a missing row is a syntactic stuck result. -/
theorem empty_rule_fixture_is_stuck :
    step stuckMachine initialConfiguration = .stuck := rfl

/-- Fixture evaluation: fuel exhaustion, not a non-halting statement. -/
theorem looping_fixture_exhausts_bounded_fuel :
    execute loopingMachine 1 initialConfiguration =
      .fuelExhausted (applyRule loopingRule initialConfiguration) := rfl

/-- Fixture evaluation. -/
theorem write_and_halt_executes_to_syntactic_halt :
    execute writeAndHaltMachine 1 initialConfiguration = .halted := rfl

/-- Fixture evaluation: one halted result, two supplied policies, two values. -/
theorem syntactic_halt_does_not_select_direct_machine_policy :
    acceptHalted.decide StepResult.halted = true ∧
      leaveAllOpen.decide StepResult.halted = false := ⟨rfl, rfl⟩

end DirectTM

/-! ## Token code (legacy `TokenCode.lean`) -/

namespace TokenCode

open DirectTM

def encodeTapeSymbol : TapeSymbol → Nat
  | .blank => 0
  | .marked => 1

def decodeTapeSymbol : Nat → Option TapeSymbol
  | 0 => some .blank
  | 1 => some .marked
  | _ => none

def encodeMove : Move → Nat
  | .left => 0
  | .right => 1
  | .stay => 2

def decodeMove : Nat → Option Move
  | 0 => some .left
  | 1 => some .right
  | 2 => some .stay
  | _ => none

/-- One rule is a complete five-token frame. -/
def encodeRule (rule : Rule) : List Nat :=
  [rule.state, encodeTapeSymbol rule.scanned, rule.nextState,
    encodeTapeSymbol rule.write, encodeMove rule.move]

def encodeRules : List Rule → List Nat
  | [] => []
  | rule :: rules => encodeRule rule ++ encodeRules rules

/-- Parse complete frames only; an incomplete suffix or invalid tag is rejected. -/
def decodeRules : List Nat → Option (List Rule)
  | [] => some []
  | state :: scannedCode :: nextState :: writtenCode :: moveCode :: rest =>
    match decodeTapeSymbol scannedCode with
    | none => none
    | some scanned =>
      match decodeTapeSymbol writtenCode with
      | none => none
      | some written =>
        match decodeMove moveCode with
        | none => none
        | some move =>
          match decodeRules rest with
          | none => none
          | some rules =>
            some (Rule.mk state scanned nextState written move :: rules)
  | _ => none

def encodeMachine (machine : Machine) : List Nat :=
  machine.haltState :: encodeRules machine.rules

def decodeMachine : List Nat → Option Machine
  | [] => none
  | haltState :: ruleCode =>
    match decodeRules ruleCode with
    | none => none
    | some rules => some { haltState := haltState, rules := rules }

theorem decodeTapeSymbol_encodeTapeSymbol (symbol : TapeSymbol) :
    decodeTapeSymbol (encodeTapeSymbol symbol) = some symbol := by
  cases symbol <;> rfl

theorem decodeMove_encodeMove (move : Move) :
    decodeMove (encodeMove move) = some move := by
  cases move <;> rfl

theorem decodeRules_encodeRules (rules : List Rule) :
    decodeRules (encodeRules rules) = some rules := by
  induction rules with
  | nil => rfl
  | cons rule rules ih =>
    cases rule with
    | mk state scanned nextState written move =>
      show decodeRules (state :: encodeTapeSymbol scanned :: nextState ::
        encodeTapeSymbol written :: encodeMove move :: encodeRules rules) = _
      simp only [decodeRules, decodeTapeSymbol_encodeTapeSymbol, decodeMove_encodeMove, ih]

theorem decodeMachine_encodeMachine (machine : Machine) :
    decodeMachine (encodeMachine machine) = some machine := by
  cases machine with
  | mk haltState rules =>
    simp only [encodeMachine, decodeMachine, decodeRules_encodeRules]

/-- New: the machine encoder is injective. -/
theorem encodeMachine_injective (first second : Machine)
    (h : encodeMachine first = encodeMachine second) : first = second := by
  have hd := congrArg decodeMachine h
  rw [decodeMachine_encodeMachine, decodeMachine_encodeMachine] at hd
  exact Option.some.inj hd

/-- New: an encoded rule list has five tokens per rule. -/
theorem encodeRules_length (rules : List Rule) :
    (encodeRules rules).length = 5 * rules.length := by
  induction rules with
  | nil => rfl
  | cons rule rules ih =>
    show (encodeRule rule ++ encodeRules rules).length = 5 * (rules.length + 1)
    rw [List.length_append, ih, Nat.mul_succ, Nat.add_comm]
    rfl

/-- New: an encoded machine has `1 + 5 * rules` tokens. -/
theorem encodeMachine_length (machine : Machine) :
    (encodeMachine machine).length = 5 * machine.rules.length + 1 := by
  show (encodeRules machine.rules).length + 1 = _
  rw [encodeRules_length]

/-- Fixture evaluation: the halt-state header is required. -/
theorem empty_machine_code_is_rejected : decodeMachine [] = none := rfl

/-- Fixture evaluation: a partial frame is rejected. -/
theorem truncated_rule_code_is_rejected : decodeMachine [0, 0, 0, 1] = none := rfl

/-- Fixture evaluation: symbol tag 2 is rejected. -/
theorem invalid_symbol_tag_is_rejected : decodeMachine [0, 0, 2, 1, 0, 0] = none := rfl

/-- Fixture evaluation: move tag 3 is rejected. -/
theorem invalid_move_tag_is_rejected : decodeMachine [0, 0, 0, 1, 0, 3] = none := rfl

end TokenCode

/-! ## Tape control (legacy `TapeControl.lean`) -/

namespace TapeControl

inductive TapeCell where
  | blank
  | marked
  deriving DecidableEq, Repr

inductive ControlOutcome where
  | advance
  | stay
  | halt
  deriving DecidableEq, Repr

structure TapeControlPresentation where
  scanned : TapeCell
  outcome : ControlOutcome

def haltingBlankPresentation : TapeControlPresentation where
  scanned := .blank
  outcome := .halt

def haltingMarkedPresentation : TapeControlPresentation where
  scanned := .marked
  outcome := .halt

/-- A control-only report forgets the scanned cell. -/
def controlReport (presentation : TapeControlPresentation) : ControlOutcome :=
  presentation.outcome

inductive ReadControl where
  | read
  | unread
  deriving DecidableEq, Repr

/-- `unread` is not a tape symbol: it records that the observer exposed no cell. -/
inductive ReadReport where
  | unread
  | observed (cell : TapeCell)
  deriving DecidableEq, Repr

def readCell (presentation : TapeControlPresentation) : TapeCell :=
  presentation.scanned

def readReport (control : ReadControl)
    (presentation : TapeControlPresentation) : ReadReport :=
  match control with
  | .read => .observed (readCell presentation)
  | .unread => .unread

structure SemanticAdapter where
  decide : TapeCell → Bool

def blankAcceptingAdapter : SemanticAdapter where
  decide := fun cell =>
    match cell with
    | .blank => true
    | .marked => false

def blankRejectingAdapter : SemanticAdapter where
  decide := fun _ => false

/-- A supplied content contract separating the two halting presentations. -/
def contentContract (presentation : TapeControlPresentation) : Bool :=
  match presentation.scanned with
  | .blank =>
    match presentation.outcome with
    | .advance => false
    | .stay => false
    | .halt => true
  | .marked => false

structure TerminalPolicy where
  decide : ControlOutcome → Bool

def acceptHalt : TerminalPolicy where
  decide := fun outcome =>
    match outcome with
    | .advance => false
    | .stay => false
    | .halt => true

def rejectAll : TerminalPolicy where
  decide := fun _ => false

/-- Fixture evaluation. -/
theorem blank_is_a_declared_tape_cell :
    haltingBlankPresentation.scanned = TapeCell.blank := rfl

/-- Fixture evaluation. -/
theorem halting_presentations_share_control_report :
    controlReport haltingBlankPresentation = controlReport haltingMarkedPresentation := rfl

/-- Fixture evaluation. -/
theorem read_is_syntactic_selection :
    readCell haltingBlankPresentation = TapeCell.blank := rfl

/-- Fixture evaluation. -/
theorem unread_report_forgets_scanned_cell :
    readReport ReadControl.unread haltingBlankPresentation =
      readReport ReadControl.unread haltingMarkedPresentation := rfl

/-- Fixture evaluation of the two adapters. -/
theorem same_read_token_allows_distinct_semantic_adapters :
    blankAcceptingAdapter.decide (readCell haltingBlankPresentation) = true ∧
      blankRejectingAdapter.decide (readCell haltingBlankPresentation) = false :=
  ⟨rfl, rfl⟩

/-- Fixture evaluation. -/
theorem shared_halt_control_splits_content_contract :
    contentContract haltingBlankPresentation = true ∧
      contentContract haltingMarkedPresentation = false := ⟨rfl, rfl⟩

/-- Fixture evaluation. -/
theorem syntactic_halt_does_not_select_terminal_policy :
    acceptHalt.decide ControlOutcome.halt = true ∧
      rejectAll.decide ControlOutcome.halt = false := ⟨rfl, rfl⟩

/-- A control-only decision cannot decide the content contract. -/
theorem same_halt_control_blocks_control_only_decider :
    ¬ (∃ decide : ControlOutcome → Bool,
      ∀ presentation, decide (controlReport presentation) =
        contentContract presentation) := by
  intro ⟨decide, h⟩
  have blank : decide ControlOutcome.halt = true := h haltingBlankPresentation
  have marked : decide ControlOutcome.halt = false := h haltingMarkedPresentation
  exact Bool.noConfusion (blank.symm.trans marked)

/-- An observer that reports only `unread` cannot decide the content contract. -/
theorem unread_report_blocks_content_decider :
    ¬ (∃ decide : ReadReport → Bool,
      ∀ presentation, decide (readReport ReadControl.unread presentation) =
        contentContract presentation) := by
  intro ⟨decide, h⟩
  have blank : decide ReadReport.unread = true := h haltingBlankPresentation
  have marked : decide ReadReport.unread = false := h haltingMarkedPresentation
  exact Bool.noConfusion (blank.symm.trans marked)

/-- New: the reading observer does decide the content contract on halting presentations. -/
theorem read_report_decides_content_on_halt :
    ∃ decide : ReadReport → Bool,
      ∀ presentation : TapeControlPresentation, presentation.outcome = .halt →
        decide (readReport ReadControl.read presentation) = contentContract presentation := by
  refine ⟨fun report => match report with
    | .observed .blank => true
    | _ => false, ?_⟩
  intro ⟨scanned, outcome⟩ hhalt
  cases hhalt
  cases scanned <;> rfl

end TapeControl

/-! ## Finite transition and invariants (legacy `TapeTransition.lean`) -/

namespace TapeTransition

open TapeControl

inductive Configuration where
  | runningBlank
  | runningMarked
  | haltedBlank
  | haltedMarked
  deriving DecidableEq, Repr

structure TransitionResult where
  outcome : ControlOutcome
  next : Configuration
  deriving DecidableEq, Repr

/-- The declared finite table; every next state has a blank cell. -/
def transition (configuration : Configuration) : TransitionResult :=
  match configuration with
  | .runningBlank => { outcome := .halt, next := .haltedBlank }
  | .runningMarked => { outcome := .advance, next := .runningBlank }
  | .haltedBlank => { outcome := .stay, next := .haltedBlank }
  | .haltedMarked => { outcome := .stay, next := .haltedBlank }

def nextConfiguration (configuration : Configuration) : Configuration :=
  (transition configuration).next

def transitionControl (configuration : Configuration) : ControlOutcome :=
  (transition configuration).outcome

structure ConfigurationContract where
  accepts : Configuration → Bool

/-- Constancy of the contract on report fibers. -/
def AdequateFor {Report : Type} (report : Configuration → Report)
    (contract : ConfigurationContract) : Prop :=
  ∀ first second, report first = report second →
    contract.accepts first = contract.accepts second

def Preserves (contract : ConfigurationContract) : Prop :=
  ∀ configuration, contract.accepts configuration = true →
    contract.accepts (nextConfiguration configuration) = true

def cleanTerminalContract : ConfigurationContract where
  accepts := fun configuration =>
    match configuration with
    | .runningBlank => true
    | .runningMarked => true
    | .haltedBlank => true
    | .haltedMarked => false

def markedCellContract : ConfigurationContract where
  accepts := fun configuration =>
    match configuration with
    | .runningBlank => false
    | .runningMarked => true
    | .haltedBlank => false
    | .haltedMarked => true

def fullConfigurationReport : Configuration → Configuration := fun configuration => configuration

/-- Fixture evaluation. -/
theorem transition_exposes_advance_stay_and_halt :
    transitionControl .runningMarked = .advance ∧
      transitionControl .haltedBlank = .stay ∧
      transitionControl .runningBlank = .halt := ⟨rfl, rfl, rfl⟩

/-- Every output of the table satisfies the clean-terminal contract (four cases). -/
theorem transition_output_satisfies_clean_terminal_contract :
    ∀ configuration : Configuration,
      cleanTerminalContract.accepts (nextConfiguration configuration) = true
  | .runningBlank => rfl
  | .runningMarked => rfl
  | .haltedBlank => rfl
  | .haltedMarked => rfl

/-- Preservation of the clean-terminal contract. The acceptance hypothesis inside
    `Preserves` is not needed: every output is accepted. -/
theorem transition_preserves_clean_terminal_contract :
    Preserves cleanTerminalContract := by
  intro configuration _
  exact transition_output_satisfies_clean_terminal_contract configuration

/-- Fixture evaluation: the countertrace for the marked-cell contract. -/
theorem marked_contract_countertrace :
    markedCellContract.accepts .runningMarked = true ∧
      markedCellContract.accepts (nextConfiguration .runningMarked) = false := ⟨rfl, rfl⟩

theorem transition_does_not_preserve_marked_cell_contract :
    ¬ Preserves markedCellContract := by
  intro preserves
  exact Bool.noConfusion (preserves .runningMarked rfl)

/-- Fixture evaluation. -/
theorem shared_stay_control_splits_marked_cell_contract :
    transitionControl .haltedBlank = transitionControl .haltedMarked ∧
      markedCellContract.accepts .haltedBlank = false ∧
      markedCellContract.accepts .haltedMarked = true := ⟨rfl, rfl, rfl⟩

theorem shared_stay_control_blocks_control_only_contract_decider :
    ¬ (∃ decide : ControlOutcome → Bool,
      ∀ configuration, decide (transitionControl configuration) =
        markedCellContract.accepts configuration) := by
  intro ⟨decide, h⟩
  have blank : decide ControlOutcome.stay = false := h .haltedBlank
  have marked : decide ControlOutcome.stay = true := h .haltedMarked
  exact Bool.noConfusion (blank.symm.trans marked)

theorem full_configuration_report_adequate_for_marked_cell_contract :
    AdequateFor fullConfigurationReport markedCellContract := by
  intro first second reportEqual
  change first = second at reportEqual
  cases reportEqual
  rfl

/-- Changed from the legacy statement. Legacy `TapeTransition.lean` states
    `∃ decide, ∀ c, decide c = markedCellContract.accepts c`, which does not mention the
    report and holds for any contract. Here the decider reads `fullConfigurationReport c`.
    Still holds by definition: the report is `fun c => c` and the witness is
    `markedCellContract.accepts`, closed by `rfl`. -/
theorem full_configuration_report_admits_marked_cell_decider :
    ∃ decide : Configuration → Bool,
      ∀ configuration, decide (fullConfigurationReport configuration) =
        markedCellContract.accepts configuration :=
  ⟨markedCellContract.accepts, fun _ => rfl⟩

theorem control_report_not_adequate_for_marked_cell_contract :
    ¬ AdequateFor transitionControl markedCellContract := by
  intro adequate
  exact Bool.noConfusion (adequate .haltedBlank .haltedMarked rfl)

end TapeTransition

/-! ## Replay-packet binding (legacy `Replay.lean`) -/

namespace Replay

inductive Version where
  | v1
  | v2
  deriving DecidableEq, Repr

inductive CheckerTag where
  | acceptsTrue
  | acceptsFalse
  deriving DecidableEq, Repr

inductive ContractTag where
  | requiresTrue
  | requiresFalse
  deriving DecidableEq, Repr

inductive TerminalPolicy where
  | authorizeOnVerified
  | leaveVerifiedOpen
  deriving DecidableEq, Repr

/-- Externally fixed protocol data, an input to verification. -/
structure TrustRoot where
  schemaVersion : Version
  checkerTag : CheckerTag
  checkerVersion : Version
  contractTag : ContractTag
  contractVersion : Version
  policy : TerminalPolicy
  deriving DecidableEq, Repr

/-- The source-controlled submission; `selfPass` is present and ignored. -/
structure Submission where
  payload : Bool
  claimedSchemaVersion : Version
  claimedCheckerTag : CheckerTag
  claimedCheckerVersion : Version
  claimedContractTag : ContractTag
  claimedContractVersion : Version
  selfPass : Bool
  deriving DecidableEq, Repr

inductive Verification where
  | bindingRejected
  | checkerMismatch
  | contractRejected
  | verified
  deriving DecidableEq, Repr

inductive Terminal where
  | rejected
  | open
  | authorized
  deriving DecidableEq, Repr

def checkerResult (tag : CheckerTag) (payload : Bool) : Bool :=
  match tag with
  | .acceptsTrue => payload
  | .acceptsFalse => !payload

def contractValid (tag : ContractTag) (payload : Bool) : Bool :=
  match tag with
  | .requiresTrue => payload
  | .requiresFalse => !payload

def bindingsMatch (root : TrustRoot) (submission : Submission) : Bool :=
  (submission.claimedSchemaVersion == root.schemaVersion) &&
    (submission.claimedCheckerTag == root.checkerTag) &&
    (submission.claimedCheckerVersion == root.checkerVersion) &&
    (submission.claimedContractTag == root.contractTag) &&
    (submission.claimedContractVersion == root.contractVersion)

def verify (root : TrustRoot) (submission : Submission) : Verification :=
  if bindingsMatch root submission then
    if checkerResult root.checkerTag submission.payload ==
        contractValid root.contractTag submission.payload then
      if contractValid root.contractTag submission.payload then
        .verified
      else
        .contractRejected
    else
      .checkerMismatch
  else
    .bindingRejected

def terminalize (policy : TerminalPolicy) (verification : Verification) : Terminal :=
  match verification with
  | .verified =>
    match policy with
    | .authorizeOnVerified => .authorized
    | .leaveVerifiedOpen => .open
  | .bindingRejected => .rejected
  | .checkerMismatch => .rejected
  | .contractRejected => .rejected

structure ReplayReceipt where
  root : TrustRoot
  boundSubmission : Submission
  outcome : Verification
  deriving DecidableEq, Repr

def issueReceipt (root : TrustRoot) (submission : Submission) : ReplayReceipt where
  root := root
  boundSubmission := submission
  outcome := verify root submission

inductive ReplayStatus where
  | bindingRejected
  | outcomeMismatch
  | replayed (outcome : Verification)
  deriving DecidableEq, Repr

/-- Replay checks the exact bound submission first, then recomputes the outcome. -/
def replay (receipt : ReplayReceipt) (observed : Submission) : ReplayStatus :=
  if observed = receipt.boundSubmission then
    if verify receipt.root observed == receipt.outcome then
      .replayed receipt.outcome
    else
      .outcomeMismatch
  else
    .bindingRejected

def authorizeTrueRoot : TrustRoot where
  schemaVersion := .v1
  checkerTag := .acceptsTrue
  checkerVersion := .v1
  contractTag := .requiresTrue
  contractVersion := .v1
  policy := .authorizeOnVerified

def openTrueRoot : TrustRoot where
  schemaVersion := .v1
  checkerTag := .acceptsTrue
  checkerVersion := .v1
  contractTag := .requiresTrue
  contractVersion := .v1
  policy := .leaveVerifiedOpen

def validSubmission : Submission where
  payload := true
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := false

def invalidSelfPassingSubmission : Submission where
  payload := false
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := true

def checkerTamperedSubmission : Submission where
  payload := false
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsFalse
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := true

def contractVersionTamperedSubmission : Submission where
  payload := true
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v2
  selfPass := false

def schemaVersionTamperedSubmission : Submission where
  payload := true
  claimedSchemaVersion := .v2
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := false

theorem trusted_checker_matches_true_contract (payload : Bool) :
    checkerResult authorizeTrueRoot.checkerTag payload =
      contractValid authorizeTrueRoot.contractTag payload := by
  cases payload <;> rfl

/-- Fixture evaluation. -/
theorem self_pass_cannot_authorize_invalid_content :
    verify authorizeTrueRoot invalidSelfPassingSubmission = .contractRejected := rfl

/-- Fixture evaluation. -/
theorem checker_substitution_is_binding_rejected :
    verify authorizeTrueRoot checkerTamperedSubmission = .bindingRejected := rfl

/-- Fixture evaluation. -/
theorem contract_version_substitution_is_binding_rejected :
    verify authorizeTrueRoot contractVersionTamperedSubmission = .bindingRejected := rfl

/-- Fixture evaluation. -/
theorem schema_version_substitution_is_binding_rejected :
    verify authorizeTrueRoot schemaVersionTamperedSubmission = .bindingRejected := rfl

/-- Fixture evaluation. -/
theorem issued_receipt_replays_exact_submission :
    replay (issueReceipt authorizeTrueRoot validSubmission) validSubmission =
      .replayed .verified := rfl

/-- Fixture evaluation. -/
theorem replay_rejects_payload_substitution :
    replay (issueReceipt authorizeTrueRoot validSubmission)
      invalidSelfPassingSubmission = .bindingRejected := rfl

/-- A `replayed` status implies the observed submission is the bound one. -/
theorem replayed_status_requires_bound_submission
    (receipt : ReplayReceipt) (observed : Submission) (outcome : Verification) :
    replay receipt observed = .replayed outcome →
      observed = receipt.boundSubmission := by
  intro replayed
  unfold replay at replayed
  by_cases h : observed = receipt.boundSubmission
  · exact h
  · rw [if_neg h] at replayed
    exact ReplayStatus.noConfusion replayed

/-- Fixture evaluation: one verified result, two policies, two terminals. -/
theorem terminal_policy_is_not_selected_by_verification :
    terminalize authorizeTrueRoot.policy .verified = .authorized ∧
      terminalize openTrueRoot.policy .verified = .open := ⟨rfl, rfl⟩

/-- New: verification does not read the `selfPass` field. -/
theorem verify_ignores_selfPass (root : TrustRoot) (submission : Submission) (flag : Bool) :
    verify root { submission with selfPass := flag } = verify root submission := rfl

/-- New: a receipt issued for a submission replays that submission, for every root. -/
theorem issued_receipt_replays_own_submission (root : TrustRoot) (submission : Submission) :
    replay (issueReceipt root submission) submission =
      .replayed (verify root submission) := by
  unfold replay issueReceipt
  have hb : (verify root submission == verify root submission) = true := by
    cases verify root submission <;> rfl
  rw [if_pos (rfl : submission = submission), if_pos hb]

end Replay

end OmegaCodex.Computation.AuthorizationMachines
