import ClassicalThreeNf

/-!
# DerivationAndRuntimeContracts — Contract Meta-Laws, Derivation, DDC, LLM Turn & SQL Coverage

AuthorityEffect: None. `certified_implies_authorized: false`.

Promotes Sections 2 and 11–18 of staged `atlas/ANA-057-NORMAL-FORMS/lean4/NormalForms.lean`:
- Contract authority firewall (`authority_firewall`), 3-part stem validator (`validContractStem`).
- `PFNF`, `EQNF` universal factor uniqueness, `CODA_MUR` refusal laws, `TBNF` alphabet size 38,
  `MSSN` level `-1` empty-string refusal, `ASRF` self-certification refusal.
- `LLNF` length reconstruction (`llnf_concat_reconstructs_length`).
- `PDNF` (`obl.pdnf.irreflexivity_forces_distinctness`, `obl.pdnf.no_witness_on_subsingleton`),
  `APNF` (`obl.apnf.indist_equivalence_theorem`),
  `RPNF` (`obl.rpnf.presentation_is_not_admission`),
  `IRNF` ray equivalence (`irnf_sameRay_{refl,symm,trans}`).
- Symbol Game LLM Turn Payload V1 (`llm_turn_forbids_model_authored_verdict`,
  `llm_turn_consequential_requires_valid_packet`, `llm_turn_authority_always_none`),
  immune gate (`immune_gate_blocks_any_hallucination`),
  SQL candidate coverage & student progression (`coverage_exhaustive_even_when_all_rejected`,
  `sql_student_*`, `unmatched6NFKeys_empty_iff`), and additive insert delta
  (`bqnf_additive_insert_agrees_with_recompute`).
- Unified 92-contract metadata registry check (`all_contracts_count_92`,
  `all_contracts_non_authoritative`, `all_contracts_valid_stems`).

No Mathlib, no `sorry`, no `admit`, no custom `axiom`, no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.DerivationAndRuntimeContracts

open NormalForms.RelationalDecompositions
open NormalForms.ClassicalThreeNf

/-! ## 1. Authority Firewall & Contract Stem Validation -/

inductive ContractAuthority where
  | None
  deriving DecidableEq, Repr

structure ContractMeta where
  id : String
  authorityEffect : ContractAuthority := .None
  certifiedImpliesAuthorized : Bool := false
  deriving DecidableEq, Repr

theorem authority_firewall (m : ContractMeta) : m.authorityEffect = ContractAuthority.None := by
  cases m.authorityEffect
  rfl

private def revAux {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAux xs (x :: acc)

def splitDotBytesAux (cur : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [revAux cur []]
  | c :: cs =>
    if c.toNat == 46 then revAux cur [] :: splitDotBytesAux [] cs
    else splitDotBytesAux (c :: cur) cs

def validContractStem (id : String) : Bool :=
  match splitDotBytesAux [] id.toUTF8.data.toList with
  | [[b1, b2], dom, form] => b1.toNat == 110 && b2.toNat == 102 && !(dom.isEmpty) && !(form.isEmpty)
  | _ => false

def pairwiseDistinctB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(memB x xs) && pairwiseDistinctB xs

/-! ## 2. CODA, PFP, Representation & Runtime Laws -/

structure ProposalFidelity (Base PropState : Type) where
  u : Base → PropState
  r : PropState → Base
  retraction : ∀ b : Base, r (u b) = b
  authorityEffect : ContractAuthority := .None

theorem pfnf_preserves_base_identity {Base PropState : Type}
    (P : ProposalFidelity Base PropState) (b : Base) :
    P.r (P.u b) = b := P.retraction b

theorem eqnf_universal_factor_unique {A Q B : Type}
    (π : A → Q) (hsurj : ∀ q : Q, ∃ a : A, π a = q)
    (f : A → B) (fbar1 fbar2 : Q → B)
    (h1 : ∀ a, fbar1 (π a) = f a)
    (h2 : ∀ a, fbar2 (π a) = f a) :
    ∀ q : Q, fbar1 q = fbar2 q := by
  intro q
  match hsurj q with
  | ⟨a, ha⟩ => rw [← ha, h1 a, h2 a]

inductive RouteCodaMur where
  | TransportOk
  | DegradedTransportWithLoss
  | AuthorityLaundering
  | LossLedgerMissing
  | TransportViolation
  | Unsupported
  deriving DecidableEq, Repr

structure CodaMurPacket where
  commutationVerified : Bool
  targetVerifierExecuted : Bool
  distinctionsErased : Bool
  lossLedgerPresent : Bool

def routeCodaMur (p : CodaMurPacket) : RouteCodaMur :=
  if !p.targetVerifierExecuted then .AuthorityLaundering
  else if !p.commutationVerified then .TransportViolation
  else if p.distinctionsErased && !p.lossLedgerPresent then .LossLedgerMissing
  else if p.distinctionsErased then .DegradedTransportWithLoss
  else .TransportOk

theorem coda_mur_refuses_unledgered_loss (p : CodaMurPacket)
    (hv : p.targetVerifierExecuted = true)
    (hc : p.commutationVerified = true)
    (he : p.distinctionsErased = true)
    (hl : p.lossLedgerPresent = false) :
    routeCodaMur p = .LossLedgerMissing := by
  unfold routeCodaMur; rw [hv, hc, he, hl]; rfl

theorem coda_mur_refuses_bypassed_verifier (p : CodaMurPacket)
    (hv : p.targetVerifierExecuted = false) :
    routeCodaMur p = .AuthorityLaundering := by
  unfold routeCodaMur; rw [hv]; rfl

def tbnfAlphabet : List Char :=
  ['a','b','c','d','e','f','g','h','i','j','k','l','m',
   'n','o','p','q','r','s','t','u','v','w','x','y','z',
   '0','1','2','3','4','5','6','7','8','9','<','>']

theorem tbnf_alphabet_size_38 : tbnfAlphabet.length = 38 := rfl

inductive RouteMSSNF where
  | AcceptMSSN | RejectSmuggledContainer | RejectUndeclaredTerminal
  | RejectParseFailure | RejectBudgetOverflow | RejectDiagonalSelfLoop
  | RejectUncertifiedLift | EscalateToSemanticEvaluator
  deriving DecidableEq, Repr

def mssnActiveAlphabet (level : Int) : List Char :=
  if level < 0 then [] else tbnfAlphabet.take level.toNat

def routeMSSNFChars (level : Int) (wire : Option (List Char)) (nodes depth : Nat)
    (retractionOk : Bool) : RouteMSSNF :=
  if level = -1 then
    match wire with
    | some _ => .RejectSmuggledContainer
    | none => .AcceptMSSN
  else
    match wire with
    | none => .RejectParseFailure
    | some cs =>
      if decide (cs.length > 65536) || decide (nodes > 4096) || decide (depth > 32) then
        .RejectBudgetOverflow
      else if !(allB (fun c => memB c (mssnActiveAlphabet level)) cs) then
        .RejectUndeclaredTerminal
      else if !retractionOk then .RejectUncertifiedLift
      else .AcceptMSSN

theorem mssn_level_neg1_refuses_empty_string :
    routeMSSNFChars (-1) (some []) 0 0 true = .RejectSmuggledContainer := rfl

inductive RouteASRF where
  | Accept
  | SelfReferenceRefusal
  deriving DecidableEq, Repr

def reachableB {Node : Type} [DecidableEq Node]
    (edges : List (Node × Node)) : Nat → List Node → Node → Bool
  | 0, frontier, target => memB target frontier
  | fuel + 1, frontier, target =>
    if memB target frontier then true
    else
      let next := frontier ++ (edges.filter (fun e => memB e.1 frontier)).map Prod.snd
      reachableB edges fuel next target

def routeASRF {Hash : Type} [DecidableEq Hash]
    (caller target : Hash) (callGraph : List (Hash × Hash)) : RouteASRF :=
  if caller = target then .SelfReferenceRefusal
  else if reachableB callGraph callGraph.length [target] caller then .SelfReferenceRefusal
  else .Accept

theorem asrf_refuses_self_cert {Hash : Type} [DecidableEq Hash]
    (h : Hash) (g : List (Hash × Hash)) :
    routeASRF h h g = .SelfReferenceRefusal := by
  dsimp [routeASRF]
  rw [ite_eq_left rfl]

/-! ## 3. DDC Scale-Descent Length Law (`LLNF`) -/

structure ScaleDescentLedger (α : Type) where
  initialDim : Nat
  targetDim : Nat
  projected : List α
  droppedTail : List α

theorem llnf_concat_reconstructs_length {α : Type} (l : ScaleDescentLedger α)
    (h1 : l.targetDim ≤ l.initialDim)
    (h2 : l.projected.length = l.targetDim)
    (h3 : l.droppedTail.length = l.initialDim - l.targetDim) :
    (l.projected ++ l.droppedTail).length = l.initialDim := by
  rw [List.length_append, h2, h3]
  omega

/-! ## 4. Derivation Laws (`PDNF`, `APNF`, `RPNF`, `IRNF`) -/

structure PrimitiveDiff (α : Type) where
  witnessCount : α → α → Nat
  irrefl : ∀ x, witnessCount x x = 0

def PrimitiveDiff.diff {α : Type} (D : PrimitiveDiff α) (x y : α) : Prop :=
  0 < D.witnessCount x y

theorem pdnf_irreflexivity_forces_distinctness {α : Type}
    (D : PrimitiveDiff α) {x y : α} (h : D.diff x y) : x ≠ y := by
  intro heq
  rw [heq] at h
  have hz := D.irrefl y
  unfold PrimitiveDiff.diff at h
  omega

theorem pdnf_no_witness_on_subsingleton {α : Type}
    (D : PrimitiveDiff α) (hsub : ∀ x y : α, x = y) :
    ¬ ∃ x y : α, D.diff x y := by
  intro ⟨x, y, hd⟩
  exact pdnf_irreflexivity_forces_distinctness D hd (hsub x y)

structure ConstructiveApartness (α : Type) where
  apart : α → α → Prop
  irrefl : ∀ x, ¬ apart x x
  symm : ∀ x y, apart x y → apart y x
  cotrans : ∀ x y z, apart x y → apart x z ∨ apart z y

def ConstructiveApartness.indist {α : Type} (A : ConstructiveApartness α) (x y : α) : Prop :=
  ¬ A.apart x y

theorem apnf_indist_is_equivalence {α : Type} (A : ConstructiveApartness α) :
    (∀ x, A.indist x x) ∧
    (∀ x y, A.indist x y → A.indist y x) ∧
    (∀ x y z, A.indist x y → A.indist y z → A.indist x z) := by
  refine ⟨A.irrefl, ?_, ?_⟩
  · intro x y hxy hyx
    exact hxy (A.symm y x hyx)
  · intro x y z hxy hyz hxz
    cases A.cotrans x z y hxz with
    | inl h1 => exact hxy h1
    | inr h2 => exact hyz h2

inductive RegimeEvent (Datum : Type) where
  | presentation : Datum → RegimeEvent Datum
  | authorization : Datum → RegimeEvent Datum
  deriving DecidableEq, Repr

def foldRegimeStep {Datum : Type} [DecidableEq Datum]
    (regime : List Datum) : RegimeEvent Datum → List Datum
  | .presentation _ => regime
  | .authorization d => if memB d regime then regime else d :: regime

theorem rpnf_presentation_leaves_regime_unchanged {Datum : Type} [DecidableEq Datum]
    (regime : List Datum) (d : Datum) :
    foldRegimeStep regime (.presentation d) = regime := rfl

structure PositiveWeightProfile (n : Nat) where
  w : Fin n → Nat
  total : Nat
  totalPos : 0 < total

def sameRay {n : Nat} (p q : PositiveWeightProfile n) : Prop :=
  ∀ i : Fin n, p.w i * q.total = q.w i * p.total

theorem irnf_sameRay_refl {n : Nat} (p : PositiveWeightProfile n) : sameRay p p :=
  fun _ => rfl

theorem irnf_sameRay_symm {n : Nat} {p q : PositiveWeightProfile n}
    (h : sameRay p q) : sameRay q p :=
  fun i => (h i).symm

theorem irnf_sameRay_trans {n : Nat} {p q r : PositiveWeightProfile n}
    (h1 : sameRay p q) (h2 : sameRay q r) : sameRay p r := by
  intro i
  have hmul : q.total * (p.w i * r.total) = q.total * (r.w i * p.total) := by
    calc
      q.total * (p.w i * r.total)
          = (p.w i * q.total) * r.total := by rw [← Nat.mul_assoc, Nat.mul_comm q.total (p.w i)]
      _   = (q.w i * p.total) * r.total := by rw [h1 i]
      _   = (q.w i * r.total) * p.total := by rw [Nat.mul_assoc, Nat.mul_comm p.total r.total, ← Nat.mul_assoc]
      _   = (r.w i * q.total) * p.total := by rw [h2 i]
      _   = q.total * (r.w i * p.total) := by rw [Nat.mul_comm (r.w i) q.total, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left q.totalPos hmul

/-! ## 5. LLM Turn Payload V1 & Immune Gate -/

inductive LlmRole where
  | user | assistant | system | tool
  deriving DecidableEq, Repr

inductive LlmTurnKind where
  | prose | code_change | claimed_result | tool_result | status
  deriving DecidableEq, Repr

def LlmTurnKind.isConsequential : LlmTurnKind → Bool
  | .code_change => true
  | .claimed_result => true
  | _ => false

inductive RequiredReplyField where
  | PACKET_ID | PARENT | CANDIDATE | RUN_ROOT | OPEN_OBSTRUCTIONS | AUTHORITY_EFFECT
  deriving DecidableEq, Repr

def lowerHexChars : List Char :=
  ['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']

def isSha256Hex64 (cs : List Char) : Bool :=
  decide (cs.length = 64) && allB (fun c => memB c lowerHexChars) cs

def isOptSha256Hex64 : Option (List Char) → Bool
  | none => true
  | some cs => isSha256Hex64 cs

structure LlmTurnPayloadV1 where
  objectiveLen : Nat
  role : LlmRole
  turnKind : LlmTurnKind
  contentSha256 : List Char
  contentByteCount : Nat
  candidateBudget : Nat
  operationBudget : Nat
  requiredReplyFields : List RequiredReplyField
  parentPacketId : Option (List Char)
  conversationRootId : Option (List Char)
  authorityEffect : ContractAuthority := .None
  hasForbiddenModelVerdictField : Bool := false
  deriving DecidableEq, Repr

inductive RouteLlmTurn where
  | AcceptTypedTurn
  | ProsePromptRefused
  | RejectForbiddenModelField
  | RejectSchemaViolation
  deriving DecidableEq, Repr

def is_llm_turn_v1_valid (p : LlmTurnPayloadV1) : Bool :=
  decide (1 ≤ p.objectiveLen) && decide (p.objectiveLen ≤ 8192) &&
  isSha256Hex64 p.contentSha256 &&
  decide (p.contentByteCount ≤ 1048576) &&
  decide (1 ≤ p.candidateBudget) && decide (p.candidateBudget ≤ 32) &&
  decide (1 ≤ p.operationBudget) && decide (p.operationBudget ≤ 4096) &&
  decide (1 ≤ p.requiredReplyFields.length) && decide (p.requiredReplyFields.length ≤ 32) &&
  pairwiseDistinctB p.requiredReplyFields &&
  isOptSha256Hex64 p.parentPacketId &&
  isOptSha256Hex64 p.conversationRootId &&
  !(p.hasForbiddenModelVerdictField)

def routeLlmTurn (packetPresent : Bool) (p : LlmTurnPayloadV1) : RouteLlmTurn :=
  if p.hasForbiddenModelVerdictField then .RejectForbiddenModelField
  else if !packetPresent then
    if p.turnKind.isConsequential then .ProsePromptRefused else .AcceptTypedTurn
  else if is_llm_turn_v1_valid p then .AcceptTypedTurn
  else if p.turnKind.isConsequential then .ProsePromptRefused
  else .RejectSchemaViolation

theorem llm_turn_forbids_model_authored_verdict (packetPresent : Bool) (p : LlmTurnPayloadV1)
    (hforb : p.hasForbiddenModelVerdictField = true) :
    routeLlmTurn packetPresent p = .RejectForbiddenModelField := by
  unfold routeLlmTurn; rw [hforb]; rfl

theorem llm_turn_consequential_requires_valid_packet (p : LlmTurnPayloadV1)
    (hnf : p.hasForbiddenModelVerdictField = false)
    (hcons : p.turnKind.isConsequential = true) :
    routeLlmTurn false p = .ProsePromptRefused := by
  unfold routeLlmTurn; rw [hnf, hcons]; rfl

theorem llm_turn_authority_always_none (p : LlmTurnPayloadV1) :
    p.authorityEffect = ContractAuthority.None := by
  cases p.authorityEffect; rfl

inductive PromptSlotKind where
  | IntentAnalysis | EntityExtraction | ContextRecognition
  | LogicStructure | DataReference | OutputFormat
  deriving DecidableEq, Repr

def allPromptSlots : List PromptSlotKind :=
  [.IntentAnalysis, .EntityExtraction, .ContextRecognition,
   .LogicStructure, .DataReference, .OutputFormat]

inductive BindingStatus where | Confirmed | Derived | Unbound
  deriving DecidableEq, Repr

inductive ImmuneTokenClass where
  | ValidatedMathToken | HallucinatedToken | InventedFact | FalseData | CorruptedSequence
  deriving DecidableEq, Repr

inductive FailClosedGateVerdict where | VerifiedOutput | RejectedOutput
  deriving DecidableEq, Repr

structure PromptImmuneGatePacket where
  parsedSlots : List PromptSlotKind
  scratchpadBindings : List BindingStatus
  tokens : List ImmuneTokenClass
  verificationCheckPassed : Bool
  factualityCheckPassed : Bool
  authorityEffect : ContractAuthority := .None

def isTokenAdmitted : ImmuneTokenClass → Bool
  | .ValidatedMathToken => true
  | _ => false

def isBindingGround : BindingStatus → Bool
  | .Confirmed => true
  | .Derived => true
  | .Unbound => false

def evaluateImmuneGate (p : PromptImmuneGatePacket) : FailClosedGateVerdict :=
  if subsetB allPromptSlots p.parsedSlots &&
     allB isBindingGround p.scratchpadBindings &&
     allB isTokenAdmitted p.tokens &&
     p.verificationCheckPassed &&
     p.factualityCheckPassed then
    .VerifiedOutput
  else
    .RejectedOutput

theorem immune_gate_blocks_any_hallucination (p : PromptImmuneGatePacket)
    (tok : ImmuneTokenClass) (hmem : memP tok p.tokens) (hbad : isTokenAdmitted tok = false) :
    evaluateImmuneGate p = .RejectedOutput := by
  unfold evaluateImmuneGate
  have hnotall : allB isTokenAdmitted p.tokens = false := by
    cases hall : allB isTokenAdmitted p.tokens with
    | false => rfl
    | true =>
      have ht := (allB_eq_true_iff isTokenAdmitted p.tokens).mp hall tok hmem
      rw [hbad] at ht
      exact Bool.noConfusion ht
  rw [hnotall]
  cases subsetB allPromptSlots p.parsedSlots <;>
    cases allB isBindingGround p.scratchpadBindings <;>
    cases p.verificationCheckPassed <;>
    cases p.factualityCheckPassed <;> rfl

/-! ## 6. SQL Candidate Coverage, Student Progression & Additive Insert Delta -/

inductive CandidateVerdict where | accept | reject | refuse
  deriving DecidableEq, Repr

structure CandidateProblem (Id Digest : Type) where
  problemId : Id
  carrierDigest : Option Digest
  declaredCount : Nat
  authorityEffect : ContractAuthority := .None

structure CandidateCarrierRow (Id Digest : Type) where
  problemId : Id
  candidateId : Id
  inputDigest : Digest
  deriving DecidableEq, Repr

structure CandidateCheckRow (Id Digest : Type) where
  problemId : Id
  candidateId : Id
  inputDigest : Digest
  verdict : CandidateVerdict
  evidenceDigest : Digest
  deriving DecidableEq, Repr

def isExhaustiveCoverage {Id Digest : Type} [DecidableEq Id] [DecidableEq Digest]
    (p : CandidateProblem Id Digest)
    (carrier : List (CandidateCarrierRow Id Digest))
    (checks : List (CandidateCheckRow Id Digest)) : Bool :=
  let cRows := carrier.filter (fun r => decide (r.problemId = p.problemId))
  let kRows := checks.filter (fun r => decide (r.problemId = p.problemId))
  let cIds := cRows.map (fun r => r.candidateId)
  let kIds := kRows.map (fun r => r.candidateId)
  let digestOk :=
    allB (fun k =>
      allB (fun c =>
        if k.candidateId = c.candidateId then decide (k.inputDigest = c.inputDigest)
        else true) cRows) kRows
  match p.carrierDigest with
  | none => false
  | some _ =>
    decide (0 < p.declaredCount) &&
    decide (cRows.length = p.declaredCount) &&
    decide (kRows.length = p.declaredCount) &&
    pairwiseDistinctB cIds &&
    pairwiseDistinctB kIds &&
    subsetB cIds kIds &&
    subsetB kIds cIds &&
    digestOk

def exProblem : CandidateProblem Nat Nat := ⟨1, some 999, 2, .None⟩
def exCarrier : List (CandidateCarrierRow Nat Nat) := [⟨1, 10, 100⟩, ⟨1, 20, 200⟩]
def exChecksAllRefused : List (CandidateCheckRow Nat Nat) :=
  [⟨1, 10, 100, .reject, 501⟩, ⟨1, 20, 200, .refuse, 502⟩]

theorem coverage_exhaustive_even_when_all_rejected :
    isExhaustiveCoverage exProblem exCarrier exChecksAllRefused = true := rfl

inductive StudentAttr where
  | student_id | student_name | course_code | course_title | instructor_id | instructor_office
  deriving DecidableEq, Repr

private def is3nfFds {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => allB (fun a => isPrimeB candidateKeys a) fd.rhs) nonTrivialFDs

private def isBcnfFds {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd => isSuperkeyB candidateKeys fd.lhs) nonTrivialFDs

def student1NFKeys : List (List StudentAttr) := [[.student_id, .course_code]]
def student1NFFDs : List (FD StudentAttr) :=
  [ ⟨[.student_id], [.student_name]⟩
  , ⟨[.course_code], [.course_title]⟩
  , ⟨[.student_id, .course_code], [.instructor_id, .instructor_office]⟩
  , ⟨[.instructor_id], [.instructor_office]⟩ ]

def student2NFRegKeys : List (List StudentAttr) := [[.student_id, .course_code]]
def student2NFRegFDs : List (FD StudentAttr) :=
  [ ⟨[.student_id, .course_code], [.instructor_id, .instructor_office]⟩
  , ⟨[.instructor_id], [.instructor_office]⟩ ]

theorem sql_student_1nf_fails_3nf : is3nfFds student1NFKeys student1NFFDs = false := rfl
theorem sql_student_2nf_reg_fails_3nf : is3nfFds student2NFRegKeys student2NFRegFDs = false := rfl
theorem sql_student_bcnf_students_ok :
    isBcnfFds [[StudentAttr.student_id]] [⟨[.student_id], [.student_name]⟩] = true := rfl
theorem sql_student_bcnf_courses_ok :
    isBcnfFds [[StudentAttr.course_code]] [⟨[.course_code], [.course_title]⟩] = true := rfl
theorem sql_student_bcnf_instructors_ok :
    isBcnfFds [[StudentAttr.instructor_id]] [⟨[.instructor_id], [.instructor_office]⟩] = true := rfl
theorem sql_student_bcnf_regs_ok :
    isBcnfFds [[StudentAttr.student_id, .course_code]]
      [⟨[.student_id, .course_code], [.instructor_id]⟩] = true := rfl

def unmatched6NFKeys {K : Type} [DecidableEq K] (keysA keysB : List K) : List K :=
  diffL keysA keysB ++ diffL keysB keysA

theorem unmatched6NFKeys_empty_iff {K : Type} [DecidableEq K] (keysA keysB : List K) :
    (∀ k, ¬ memP k (unmatched6NFKeys keysA keysB)) ↔ (∀ k, memP k keysA ↔ memP k keysB) := by
  unfold unmatched6NFKeys
  constructor
  · intro h k
    constructor
    · intro ha
      cases hb : memB k keysB with
      | true => exact (memB_eq_true_iff k keysB).mp hb
      | false =>
        have hnb : ¬ memP k keysB := fun hp =>
          Bool.noConfusion (hb.symm.trans ((memB_eq_true_iff k keysB).mpr hp))
        exact False.elim (h k ((memP_append k _ _).mpr (Or.inl ((memP_diffL k _ _).mpr ⟨ha, hnb⟩))))
    · intro hb
      cases ha : memB k keysA with
      | true => exact (memB_eq_true_iff k keysA).mp ha
      | false =>
        have hna : ¬ memP k keysA := fun hp =>
          Bool.noConfusion (ha.symm.trans ((memB_eq_true_iff k keysA).mpr hp))
        exact False.elim (h k ((memP_append k _ _).mpr (Or.inr ((memP_diffL k _ _).mpr ⟨hb, hna⟩))))
  · intro heq k hm
    cases (memP_append k _ _).mp hm with
    | inl h1 =>
      match (memP_diffL k _ _).mp h1 with
      | ⟨ha, hnb⟩ => exact hnb ((heq k).mp ha)
    | inr h2 =>
      match (memP_diffL k _ _).mp h2 with
      | ⟨hb, hna⟩ => exact hna ((heq k).mpr hb)

structure RegionAgg where
  totalSales : Int
  saleCount : Int
  deriving DecidableEq, Repr

def recomputeRegion {Region : Type} [DecidableEq Region]
    (reg : Region) : List (Nat × Region × Int) → RegionAgg
  | [] => ⟨0, 0⟩
  | (_, r, amt) :: rest =>
    let sub := recomputeRegion reg rest
    if r = reg then ⟨sub.totalSales + amt, sub.saleCount + 1⟩ else sub

def applyAdditiveInsertDelta {Region : Type} [DecidableEq Region]
    (reg newRegion : Region) (newAmount : Int) (agg : RegionAgg) : RegionAgg :=
  if newRegion = reg then ⟨agg.totalSales + newAmount, agg.saleCount + 1⟩ else agg

theorem bqnf_additive_insert_agrees_with_recompute {Region : Type} [DecidableEq Region]
    (reg newRegion : Region) (saleId : Nat) (newAmount : Int)
    (rows : List (Nat × Region × Int)) :
    applyAdditiveInsertDelta reg newRegion newAmount (recomputeRegion reg rows) =
      recomputeRegion reg ((saleId, newRegion, newAmount) :: rows) := by
  change (if newRegion = reg then
      ⟨(recomputeRegion reg rows).totalSales + newAmount, (recomputeRegion reg rows).saleCount + 1⟩
    else recomputeRegion reg rows) =
    (if newRegion = reg then
      ⟨(recomputeRegion reg rows).totalSales + newAmount, (recomputeRegion reg rows).saleCount + 1⟩
    else recomputeRegion reg rows)
  rfl

/-! ## 7. Unified 92-Contract Metadata List Check -/

def allContractIds92 : List String :=
  [ "nf.classical.0nf", "nf.classical.1nf", "nf.classical.2nf", "nf.classical.3nf",
    "nf.classical.eknf", "nf.classical.bcnf", "nf.classical.4nf", "nf.classical.etnf",
    "nf.classical.rfnf", "nf.classical.sknf", "nf.classical.5nf", "nf.classical.6nf",
    "nf.classical.dknf", "nf.classical.nf2", "nf.bridge.wir_relvar",
    "nf.operational.schema-totality", "nf.change.bqnf", "nf.change.bqnf_fsp",
    "nf.coda.gbqnf", "nf.mssn.bqnf", "nf.change.rational_quotient",
    "nf.change.sign_switching", "nf.cochain.dhnf", "nf.coda.tsnf", "nf.ai.ascnf",
    "nf.fsp.bssnf", "nf.fsp.micnf", "nf.change.bqnf_fermion_sign", "nf.physics.bqnf_fsign",
    "nf.physics.bianchi_regge", "nf.physics.bqnf_regge", "nf.physics.cdt_fermion_sign",
    "nf.pfp.pfnf", "nf.coda.eqnf", "nf.coda.mur_transport", "nf.compilation.cpnf",
    "nf.representation.tbnf", "nf.representation.dbcnf", "nf.mssn.mssnf",
    "nf.runtime.zfnf", "nf.recursion.asrf", "nf.cohomology.acnf",
    "nf.ddc.hodge_canonical", "nf.ddc.trace_merkle", "nf.ddc.context_boundary",
    "nf.ddc.loss_ledger", "nf.ddc.refusal_receipt", "nf.ddc.terminal_partition",
    "nf.ddc.lift_ledger", "nf.ddc.dual_witness", "nf.derivation.pdnf",
    "nf.derivation.apnf", "nf.derivation.obnf", "nf.derivation.aonf",
    "nf.derivation.rpnf", "nf.derivation.scnf", "nf.derivation.ignf",
    "nf.derivation.irnf", "nf.derivation.lsnf", "nf.derivation.sernf",
    "nf.ontology.ainf", "nf.epistemic.authority", "nf.epistemic.cnf",
    "nf.epistemic.efnf", "nf.security.efnf", "nf.epistemic.enf",
    "nf.epistemic.freshness", "nf.epistemic.location", "nf.epistemic.nar_nf",
    "nf.epistemic.observer", "nf.epistemic.odnf", "nf.epistemic.onf",
    "nf.epistemic.pvnf", "nf.epistemic.replica", "nf.epistemic.snnf",
    "nf.epistemic.state", "nf.evidence.cdc", "nf.evidence.certificate",
    "nf.evidence.ddanf", "nf.evidence.loss_ledger", "nf.evidence.provenance",
    "nf.logic.qanf", "nf.motion.flow_control", "nf.motion.horizon_emission",
    "nf.motion.locality_lrb", "nf.experimental.7nf", "nf.experimental.bell_contextuality",
    "nf.experimental.gauge", "nf.experimental.gauge_fsp", "nf.experimental.qm_classical",
    "nf.experimental.quantum_observer_ontology", "nf.protocol.llm_turn_v1" ]

def allContracts : List ContractMeta :=
  allContractIds92.map (fun cid => { id := cid })

theorem all_contracts_count_92 : allContracts.length = 92 := rfl

theorem all_contracts_non_authoritative :
    allB (fun c => !c.certifiedImpliesAuthorized) allContracts = true := rfl

theorem all_contracts_valid_stems :
    allB (fun c => validContractStem c.id) allContracts = true := rfl

#print axioms authority_firewall
#print axioms pfnf_preserves_base_identity
#print axioms eqnf_universal_factor_unique
#print axioms coda_mur_refuses_unledgered_loss
#print axioms coda_mur_refuses_bypassed_verifier
#print axioms tbnf_alphabet_size_38
#print axioms mssn_level_neg1_refuses_empty_string
#print axioms asrf_refuses_self_cert
#print axioms llnf_concat_reconstructs_length
#print axioms pdnf_irreflexivity_forces_distinctness
#print axioms pdnf_no_witness_on_subsingleton
#print axioms apnf_indist_is_equivalence
#print axioms rpnf_presentation_leaves_regime_unchanged
#print axioms irnf_sameRay_refl
#print axioms irnf_sameRay_symm
#print axioms irnf_sameRay_trans
#print axioms llm_turn_forbids_model_authored_verdict
#print axioms llm_turn_consequential_requires_valid_packet
#print axioms llm_turn_authority_always_none
#print axioms immune_gate_blocks_any_hallucination
#print axioms coverage_exhaustive_even_when_all_rejected
#print axioms sql_student_1nf_fails_3nf
#print axioms sql_student_2nf_reg_fails_3nf
#print axioms sql_student_bcnf_students_ok
#print axioms sql_student_bcnf_courses_ok
#print axioms sql_student_bcnf_instructors_ok
#print axioms sql_student_bcnf_regs_ok
#print axioms unmatched6NFKeys_empty_iff
#print axioms bqnf_additive_insert_agrees_with_recompute
#print axioms all_contracts_count_92
#print axioms all_contracts_non_authoritative
#print axioms all_contracts_valid_stems

end NormalForms.DerivationAndRuntimeContracts
