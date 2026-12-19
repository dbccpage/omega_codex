/-
  OEOS Reconstruction 001 — minimal Omega Engine Operating System kernel.

  Lean 4 core only. No Mathlib, no `sorry`, no invented axioms, no
  noncomputable definitions in the executable path.

  OEOS is the machine execution substrate. It does not own mathematical
  reasoning, semantic evaluation, operad composition, prompt interpretation,
  or epistemic authorization. Nothing in this file converts a host
  capability into semantic authority: there is no such type and no such
  constructor. Every receipt carries `AuthorityEffect.none`.

  Distinctions preserved from the Python implementation
  (`mergedpython.py`, governed task domain L13910-14912, ports
  L10881-11202, application service L14979-15645):

  * executor success (`verifying`) versus verified completion (`completed`);
  * cancellation versus failure;
  * unknown execution status versus confirmed failure;
  * registered capability versus available capability;
  * host capability versus semantic authority (no conversion exists);
  * receipt existence versus receipt verification (`checkReceipt` is an
    internal-consistency check binding a receipt to the modeled task
    record; it does not establish that execution occurred or that any
    external verifier validated a result — see R06 note at `checkReceipt`);
  * budget exhaustion versus mathematical obstruction (distinct outcomes).

  External infrastructure (cryptographic hashing, key protection, process
  isolation, network, database, provider calls) is not implemented here and
  fails closed with a typed refusal. No noncryptographic hash is substituted
  for SHA-256, and no placeholder grants authorization.
-/

namespace OEOS

/-- Task identity. A distinct wrapper so task, executor, and verifier
    identities cannot be interchanged by accident. -/
structure TaskId where
  raw : Nat
  deriving DecidableEq, Repr

/-- Executor identity (the seat that ran the task). -/
structure ExecutorId where
  raw : Nat
  deriving DecidableEq, Repr

/-- Verifier identity (the seat recorded as verifying execution).
    Distinct executor/verifier numeric identities model separation of
    seats; they do not establish actual independence of the parties
    behind the numbers. -/
structure VerifierId where
  raw : Nat
  deriving DecidableEq, Repr

/-- Where a task came from. Provenance is recorded, never promoted into
    authority. -/
inductive Origin where
  | operator
  | fixture
  | externalAdapter (adapter : Nat)
  deriving DecidableEq, Repr

/-- Provenance of a task: origin plus an opaque external custody handle for
    the request bytes. The handle is not a digest and establishes nothing
    about content; content custody is an external capability (see
    `ExternalKind.keyProtection` / `ExternalKind.cryptoHash`). -/
structure Provenance where
  origin : Origin
  requestHandle : Nat
  deriving DecidableEq, Repr

/-- The only authority effect OEOS can record. There is deliberately no
    other constructor: OEOS grants no semantic authority. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

/-- Identity of one execution attempt of a task. Assigned at `start`
    (the task's attempt counter increments), carried by the execution
    record, and required to match in the `verify` event and the
    verification record, so two executions of the same task by the same
    executor are distinguishable. This binds verification to the modeled
    attempt identity, not to result content: no content digest exists
    in this kernel (SHA-256 remains external and fail-closed). -/
structure AttemptId where
  raw : Nat
  deriving DecidableEq, Repr

/-- Resource budget. Exact naturals only; no floating point anywhere.
    Charges are caller-declared: the arithmetic below accounts for
    declared charges exactly, but does not establish that actual
    execution consumed the declared resources. Resource enforcement
    against real effects is external. -/
structure Budget where
  steps : Nat
  wallSeconds : Nat
  costMicro : Nat
  deriving DecidableEq, Repr

namespace Budget

def zero : Budget := ⟨0, 0, 0⟩

/-- Charge `cost` against `budget`. `none` iff any component would go
    negative; the caller decides whether that is a refusal or a terminal
    budget-exhaustion outcome. -/
def charge (budget cost : Budget) : Option Budget :=
  if cost.steps ≤ budget.steps ∧ cost.wallSeconds ≤ budget.wallSeconds ∧
      cost.costMicro ≤ budget.costMicro then
    some ⟨budget.steps - cost.steps,
          budget.wallSeconds - cost.wallSeconds,
          budget.costMicro - cost.costMicro⟩
  else
    none

theorem charge_zero (b : Budget) : charge b zero = some b := by
  simp [charge, zero]

theorem charge_steps_add {b c b' : Budget} (h : charge b c = some b') :
    b'.steps + c.steps = b.steps := by
  unfold charge at h
  split at h
  · rename_i hle
    injection h with h'
    subst h'
    simp only
    omega
  · contradiction

theorem charge_wall_add {b c b' : Budget} (h : charge b c = some b') :
    b'.wallSeconds + c.wallSeconds = b.wallSeconds := by
  unfold charge at h
  split at h
  · rename_i hle
    injection h with h'
    subst h'
    simp only
    omega
  · contradiction

theorem charge_cost_add {b c b' : Budget} (h : charge b c = some b') :
    b'.costMicro + c.costMicro = b.costMicro := by
  unfold charge at h
  split at h
  · rename_i hle
    injection h with h'
    subst h'
    simp only
    omega
  · contradiction

theorem charge_none_of_steps_over {b c : Budget} (h : b.steps < c.steps) :
    charge b c = none := by
  unfold charge
  split
  · rename_i hle; omega
  · rfl

end Budget

/-- Closed set of host (machine) capabilities. These describe what the
    machine can do; they are not licences and confer no semantic
    authority. -/
inductive HostCapability where
  | spawnProcess
  | readFile
  | writeFile
  | loopbackNetwork
  | database
  | providerCall
  | clock
  | randomness
  deriving DecidableEq, Repr

/-- One observed facet of a capability. `unknown` carries no evidence and
    never counts as observed-true. -/
inductive Facet where
  | observedTrue
  | observedFalse
  | unknown
  deriving DecidableEq, Repr

/-- Capability facets are independent: registration does not imply
    configuration, reachability, health, or authorization. -/
structure CapabilityRecord where
  capability : HostCapability
  registered : Facet
  configured : Facet
  reachable : Facet
  healthy : Facet
  authorized : Facet
  deriving DecidableEq, Repr

/-- A capability is available only when every facet is observed true. -/
def CapabilityRecord.available (r : CapabilityRecord) : Bool :=
  r.registered == .observedTrue && r.configured == .observedTrue &&
  r.reachable == .observedTrue && r.healthy == .observedTrue &&
  r.authorized == .observedTrue

theorem available_registered {r : CapabilityRecord}
    (h : r.available = true) : r.registered = .observedTrue := by
  unfold CapabilityRecord.available at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem available_authorized {r : CapabilityRecord}
    (h : r.available = true) : r.authorized = .observedTrue := by
  unfold CapabilityRecord.available at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- Registered is not available: a registered-but-unconfigured capability
    exists and is unavailable. -/
theorem registered_not_available :
    ∃ r : CapabilityRecord,
      r.registered = .observedTrue ∧ r.available = false :=
  ⟨⟨.spawnProcess, .observedTrue, .unknown, .unknown, .unknown, .unknown⟩,
   rfl, rfl⟩

/-- Two records agree when every facet observation is identical. -/
def CapabilityRecord.agreesWith (a b : CapabilityRecord) : Bool :=
  a.registered == b.registered && a.configured == b.configured &&
  a.reachable == b.reachable && a.healthy == b.healthy &&
  a.authorized == b.authorized

/-- A snapshot is consistent for a capability when all records for that
    capability agree on every facet. Contradictory observations of the
    same capability (e.g. one record available, another unauthorized)
    are inconsistent and must never silently become positive
    authorization. -/
def snapshotConsistentFor (snapshot : List CapabilityRecord)
    (cap : HostCapability) : Bool :=
  match snapshot.filter (fun r => r.capability == cap) with
  | [] => true
  | r :: rs => rs.all (fun s => s.agreesWith r)

/-- Snapshot well-formedness: consistency for every capability. -/
def SnapshotWellFormed (snapshot : List CapabilityRecord) : Prop :=
  ∀ cap, snapshotConsistentFor snapshot cap = true

/-- Look up availability of a capability in a snapshot. Absence from the
    snapshot is unavailability, never assumed availability, and a
    contradictory snapshot is unavailability, never authorization. -/
def snapshotAvailable (snapshot : List CapabilityRecord)
    (cap : HostCapability) : Bool :=
  snapshotConsistentFor snapshot cap &&
  snapshot.any fun r => r.capability == cap && r.available

theorem snapshotAvailable_false_of_inconsistent
    {snapshot : List CapabilityRecord} {cap : HostCapability}
    (h : snapshotConsistentFor snapshot cap = false) :
    snapshotAvailable snapshot cap = false := by
  unfold snapshotAvailable
  rw [h]
  rfl

/-- Task lifecycle states, exactly as in the Python domain
    (`TaskStateV1`, mergedpython.py L14118-14129). -/
inductive TaskState where
  | submitted
  | queued
  | preflight
  | running
  | needsInput
  | verifying
  | completed
  | refused
  | failed
  | cancelled
  | statusUnknown
  deriving DecidableEq, Repr

def TaskState.isTerminal : TaskState → Bool
  | .completed | .refused | .failed | .cancelled => true
  | _ => false

/-- The closed transition graph, exactly `ALLOWED_TRANSITIONS`
    (mergedpython.py L14140-14194). -/
def allowed : TaskState → TaskState → Bool
  | .submitted, .queued => true
  | .submitted, .refused => true
  | .submitted, .cancelled => true
  | .queued, .preflight => true
  | .queued, .refused => true
  | .queued, .failed => true
  | .queued, .cancelled => true
  | .preflight, .running => true
  | .preflight, .needsInput => true
  | .preflight, .refused => true
  | .preflight, .failed => true
  | .preflight, .cancelled => true
  | .preflight, .statusUnknown => true
  | .running, .needsInput => true
  | .running, .verifying => true
  | .running, .refused => true
  | .running, .failed => true
  | .running, .cancelled => true
  | .running, .statusUnknown => true
  | .needsInput, .queued => true
  | .needsInput, .refused => true
  | .needsInput, .failed => true
  | .needsInput, .cancelled => true
  | .verifying, .completed => true
  | .verifying, .refused => true
  | .verifying, .failed => true
  | .verifying, .cancelled => true
  | .verifying, .statusUnknown => true
  | .statusUnknown, .queued => true
  | .statusUnknown, .verifying => true
  | .statusUnknown, .failed => true
  | .statusUnknown, .cancelled => true
  | _, _ => false

theorem terminal_no_allowed {s : TaskState} (h : s.isTerminal = true)
    (t : TaskState) : allowed s t = false := by
  cases s <;> simp_all [TaskState.isTerminal, allowed] <;> cases t <;> rfl

theorem completed_only_from_verifying {s : TaskState}
    (h : allowed s .completed = true) : s = .verifying := by
  cases s <;> simp_all [allowed]

/-- What an executor reports. `succeeded` is not completion; it only earns
    the `verifying` state. `obstructed` is a mathematical obstruction
    reported by the executor, distinct from budget exhaustion. -/
inductive ExecutionDisposition where
  | succeeded
  | needsInput
  | refused
  | failed
  | statusUnknown
  | obstructed
  deriving DecidableEq, Repr

/-- What a verifier reports about a specific execution attempt
    (identified by `AttemptId` in the `verify` event). -/
inductive VerificationDisposition where
  | accepted
  | refused
  | failed
  deriving DecidableEq, Repr

/-- Typed terminal / resting outcome of a task. Budget exhaustion and
    mathematical obstruction are different constructors and cannot be
    confused. -/
inductive Outcome where
  | completedVerified
  | refused
  | failed
  | cancelled
  | statusUnknown
  | needsInput
  | budgetExhausted
  | mathematicalObstruction
  deriving DecidableEq, Repr

theorem budgetExhausted_ne_obstruction :
    Outcome.budgetExhausted ≠ Outcome.mathematicalObstruction := by decide

theorem cancelled_ne_failed : Outcome.cancelled ≠ Outcome.failed := by decide

theorem statusUnknown_ne_failed :
    Outcome.statusUnknown ≠ Outcome.failed := by decide

/-- Infrastructure capabilities OEOS does not implement in this kernel.
    Requests fail closed; see `requestExternal`. -/
inductive ExternalKind where
  | cryptoHash
  | keyProtection
  | processIsolation
  | network
  | database
  | provider
  deriving DecidableEq, Repr

/-- Typed refusals. Failures are never arbitrary strings. -/
inductive Refusal where
  | invalidTransition (fromState toState : TaskState)
  | terminalState (state : TaskState)
  | budgetExhausted
  | capabilityUnavailable (capability : HostCapability)
  | contradictoryCapability (capability : HostCapability)
  | queueFull
  | duplicateTaskId (id : TaskId)
  | staleAttempt (expected supplied : AttemptId)
  | executorVerifierSame
  | noSuccessfulExecution
  | identityMismatch
  | externalUnavailable (kind : ExternalKind)
  deriving DecidableEq, Repr

/-- External infrastructure is unimplemented here and fails closed. This
    is a refusal, not a placeholder authorization. -/
def requestExternal (kind : ExternalKind) : Except Refusal Unit :=
  .error (.externalUnavailable kind)

theorem external_always_refuses (kind : ExternalKind) :
    requestExternal kind = .error (.externalUnavailable kind) := rfl

/-- Record of one execution attempt, bound to the task, the executor,
    and the attempt identity assigned at `start`. `charged` is the
    caller-declared charge, accounted exactly; it is not measured
    resource consumption. -/
structure ExecutionRecord where
  taskId : TaskId
  executor : ExecutorId
  attempt : AttemptId
  disposition : ExecutionDisposition
  charged : Budget
  deriving DecidableEq, Repr

/-- Record of one verification, bound to the task, executor, verifier,
    and the exact attempt verified. Only a `VerificationRecord` with
    `accepted`, produced by the `verify` event on a `verifying` task
    naming the current attempt, can complete a task. -/
structure VerificationRecord where
  taskId : TaskId
  executor : ExecutorId
  verifier : VerifierId
  attempt : AttemptId
  disposition : VerificationDisposition
  deriving DecidableEq, Repr

/-- A governed task. `budget` is remaining budget; `initialBudget` is the
    admitted ceiling and never changes. `attempts` counts execution
    attempts started; the current attempt identity is `⟨attempts⟩`.

    `Task` is a public structure, so inconsistent combinations are
    constructible by hand (completed without verification, remaining
    budget above the ceiling, a foreign execution record, running
    without an executor). `Task.WellFormed` below is the invariant that
    admission establishes and every successful `step` preserves
    (`admit_wellFormed`, `step_preserves_wellFormed`); it is a predicate,
    not a dependent-type hierarchy, by design. -/
structure Task where
  id : TaskId
  state : TaskState
  initialBudget : Budget
  budget : Budget
  required : List HostCapability
  mutating : Bool
  provenance : Provenance
  executor : Option ExecutorId
  attempts : Nat
  cancelRequested : Bool
  execution : Option ExecutionRecord
  verification : Option VerificationRecord
  outcome : Option Outcome
  deriving DecidableEq, Repr

/-- Task well-formedness: the field-consistency invariant of the
    lifecycle. Remaining budget never exceeds the admitted ceiling;
    execution/verification records belong to this task and to a started
    attempt; verification exists only on terminal tasks and names the
    execution attempt it verified, by a verifier numerically distinct
    from the executor; `running`/`verifying` tasks have an executor and
    a started attempt; `verifying` rests on a successful current-attempt
    execution by the recorded executor; `completed` rests on an accepted
    verification of that attempt; outcome is absent exactly in the
    resting non-terminal states. -/
def Task.WellFormed (t : Task) : Prop :=
  t.budget.steps ≤ t.initialBudget.steps ∧
  t.budget.wallSeconds ≤ t.initialBudget.wallSeconds ∧
  t.budget.costMicro ≤ t.initialBudget.costMicro ∧
  (match t.execution with
   | none => True
   | some rec => rec.taskId = t.id ∧ 0 < rec.attempt.raw ∧
       rec.attempt.raw ≤ t.attempts) ∧
  (match t.verification, t.execution with
   | none, _ => True
   | some v, some rec =>
       t.state.isTerminal = true ∧ v.taskId = t.id ∧
       v.attempt = rec.attempt ∧ v.executor = rec.executor ∧
       v.verifier.raw ≠ rec.executor.raw
   | some _, none => False) ∧
  ((t.state = .running ∨ t.state = .verifying) →
    t.executor.isSome = true ∧ 0 < t.attempts) ∧
  (t.state = .verifying →
    match t.execution with
    | some rec => rec.disposition = .succeeded ∧
        t.executor = some rec.executor ∧ rec.attempt.raw = t.attempts
    | none => False) ∧
  (t.state = .completed →
    (match t.execution, t.verification with
     | some rec, some v =>
         rec.disposition = .succeeded ∧ v.disposition = .accepted ∧
         v.attempt = rec.attempt ∧ v.verifier.raw ≠ rec.executor.raw
     | _, _ => False) ∧
    t.outcome = some .completedVerified) ∧
  ((t.outcome = none) ↔
    t.state = .submitted ∨ t.state = .queued ∨ t.state = .preflight ∨
    t.state = .running ∨ t.state = .verifying) ∧
  (t.state = .cancelled →
    t.cancelRequested = true ∧ t.outcome = some .cancelled)

instance (t : Task) : Decidable t.WellFormed := by
  unfold Task.WellFormed
  cases t.execution <;> cases t.verification <;> infer_instance

/-- A typed admission request. -/
structure Request where
  id : TaskId
  budget : Budget
  required : List HostCapability
  mutating : Bool
  provenance : Provenance
  deriving DecidableEq, Repr

/-- Admission: every required capability must be consistently observed
    and available (not merely registered) in the snapshot.
    Contradictory observations refuse with `contradictoryCapability`
    before availability is even considered. Admission grants no
    semantic authority. -/
def admit (snapshot : List CapabilityRecord) (req : Request) :
    Except Refusal Task :=
  match req.required.find?
      (fun cap => !snapshotConsistentFor snapshot cap) with
  | some cap => .error (.contradictoryCapability cap)
  | none =>
    match req.required.find? (fun cap => !snapshotAvailable snapshot cap) with
    | some cap => .error (.capabilityUnavailable cap)
    | none =>
      .ok ⟨req.id, .submitted, req.budget, req.budget, req.required,
           req.mutating, req.provenance, none, 0, false, none, none,
           none⟩

/-- A contradictory snapshot for a required capability refuses admission
    with a typed refusal; it never becomes positive authorization. -/
theorem admit_refuses_contradictory {snapshot : List CapabilityRecord}
    {req : Request} {cap : HostCapability}
    (hmem : cap ∈ req.required)
    (hcon : snapshotConsistentFor snapshot cap = false) :
    ∃ c, admit snapshot req = .error (.contradictoryCapability c) := by
  unfold admit
  match h : req.required.find?
      (fun cap => !snapshotConsistentFor snapshot cap) with
  | some c => exact ⟨c, rfl⟩
  | none =>
    have := List.find?_eq_none.mp h cap hmem
    simp [hcon] at this

/-- Admission success implies the snapshot was consistent for every
    required capability. -/
theorem admit_ok_consistent {snapshot : List CapabilityRecord}
    {req : Request} {t : Task} (h : admit snapshot req = .ok t)
    {cap : HostCapability} (hmem : cap ∈ req.required) :
    snapshotConsistentFor snapshot cap = true := by
  unfold admit at h
  split at h
  · contradiction
  · rename_i hfind
    have := List.find?_eq_none.mp hfind cap hmem
    simpa using this

theorem admit_refuses_unavailable {snapshot : List CapabilityRecord}
    {req : Request} {cap : HostCapability}
    (hmem : cap ∈ req.required)
    (hcons : ∀ c ∈ req.required,
      snapshotConsistentFor snapshot c = true)
    (hun : snapshotAvailable snapshot cap = false) :
    ∃ c, admit snapshot req = .error (.capabilityUnavailable c) := by
  unfold admit
  match h1 : req.required.find?
      (fun cap => !snapshotConsistentFor snapshot cap) with
  | some c =>
    have hmemc := List.mem_of_find?_eq_some h1
    have hprop := List.find?_some h1
    simp [hcons c hmemc] at hprop
  | none =>
    match h : req.required.find?
        (fun cap => !snapshotAvailable snapshot cap) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      have := List.find?_eq_none.mp h cap hmem
      simp [hun] at this

theorem admit_ok_submitted {snapshot : List CapabilityRecord} {req : Request}
    {t : Task} (h : admit snapshot req = .ok t) :
    t.state = .submitted ∧ t.id = req.id ∧ t.budget = req.budget ∧
    t.execution = none ∧ t.verification = none := by
  unfold admit at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · injection h with h'
      subst h'
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Admission produces a well-formed task. -/
theorem admit_wellFormed {snapshot : List CapabilityRecord}
    {req : Request} {t : Task} (h : admit snapshot req = .ok t) :
    t.WellFormed := by
  unfold admit at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · injection h with h'
      subst h'
      refine ⟨?_, ?_, ?_, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Bounded FIFO queue of task ids. Enqueue never evicts an older task
    and refuses a duplicate task id. This is a queue model, not a
    scheduler: consistency between queue membership and task lifecycle
    state is not modeled here (see STATUS.md). -/
structure Queue where
  capacity : Nat
  entries : List TaskId
  deriving DecidableEq, Repr

/-- Queue well-formedness: no duplicate task ids, within capacity. -/
def Queue.WellFormed (q : Queue) : Prop :=
  q.entries.Nodup ∧ q.entries.length ≤ q.capacity

instance (q : Queue) : Decidable q.WellFormed := by
  unfold Queue.WellFormed
  infer_instance

def Queue.enqueue (q : Queue) (id : TaskId) : Except Refusal Queue :=
  if id ∈ q.entries then
    .error (.duplicateTaskId id)
  else if q.entries.length < q.capacity then
    .ok ⟨q.capacity, q.entries ++ [id]⟩
  else
    .error .queueFull

theorem enqueue_duplicate_refuses {q : Queue} {id : TaskId}
    (h : id ∈ q.entries) :
    q.enqueue id = .error (.duplicateTaskId id) := by
  unfold Queue.enqueue
  rw [if_pos h]

/-- Enqueue preserves queue well-formedness. -/
theorem enqueue_preserves_wellFormed {q q' : Queue} {id : TaskId}
    (hwf : q.WellFormed) (h : q.enqueue id = .ok q') :
    q'.WellFormed := by
  obtain ⟨hnodup, hlen⟩ := hwf
  unfold Queue.enqueue at h
  split at h
  · contradiction
  · rename_i hnotmem
    split at h
    · rename_i hlt
      injection h with h'
      subst h'
      refine ⟨?_, ?_⟩
      · exact List.nodup_append.mpr
          ⟨hnodup, by simp [List.Nodup], fun a ha b hb hEq => by
            simp at hb
            subst hb
            exact hnotmem (hEq ▸ ha)⟩
      · simp only [List.length_append, List.length_cons,
          List.length_nil]
        omega
    · contradiction

theorem enqueue_preserves_existing {q q' : Queue} {id : TaskId}
    (h : q.enqueue id = .ok q') :
    ∃ suffix, q'.entries = q.entries ++ suffix := by
  unfold Queue.enqueue at h
  split at h
  · contradiction
  · split at h
    · injection h with h'
      subst h'
      exact ⟨[id], rfl⟩
    · contradiction

theorem enqueue_full_refuses {q : Queue} {id : TaskId}
    (hnotmem : id ∉ q.entries)
    (h : q.capacity ≤ q.entries.length) :
    q.enqueue id = .error .queueFull := by
  unfold Queue.enqueue
  rw [if_neg hnotmem, if_neg (by omega)]

/-- Events that can be applied to a task. Every state change goes through
    `step`; there is no other constructor of a changed task in the kernel
    API. -/
inductive Event where
  | enqueue
  | preflight
  | start (executor : ExecutorId) (cost : Budget)
  | finishExecution (disposition : ExecutionDisposition) (cost : Budget)
  | verify (verifier : VerifierId) (attempt : AttemptId)
      (disposition : VerificationDisposition)
  | requestCancel
  | cancel
  | provideInput
  | markUnknown
  | requeue
  | resumeVerification
  | refuse
  | fail
  deriving DecidableEq, Repr

/-- The state an event aims at, for refusal reporting. `requestCancel`
    aims at the current state (it only sets a monotonic flag). -/
def Event.target (e : Event) (current : TaskState) : TaskState :=
  match e with
  | .enqueue => .queued
  | .preflight => .preflight
  | .start _ _ => .running
  | .finishExecution .succeeded _ => .verifying
  | .finishExecution .needsInput _ => .needsInput
  | .finishExecution .refused _ => .refused
  | .finishExecution .failed _ => .failed
  | .finishExecution .statusUnknown _ => .statusUnknown
  | .finishExecution .obstructed _ => .refused
  | .verify _ _ .accepted => .completed
  | .verify _ _ .refused => .refused
  | .verify _ _ .failed => .failed
  | .requestCancel => current
  | .cancel => .cancelled
  | .provideInput => .queued
  | .markUnknown => .statusUnknown
  | .requeue => .queued
  | .resumeVerification => .verifying
  | .refuse => .refused
  | .fail => .failed

theorem finish_target_ne_completed (d : ExecutionDisposition)
    (c : Budget) (s : TaskState) :
    Event.target (.finishExecution d c) s ≠ .completed := by
  cases d <;> simp [Event.target]

private def outcomeOfDisposition : ExecutionDisposition → Option Outcome
  | .succeeded => none
  | .needsInput => some .needsInput
  | .refused => some .refused
  | .failed => some .failed
  | .statusUnknown => some .statusUnknown
  | .obstructed => some .mathematicalObstruction

/-- The pure transition function. Deterministic; replaying the same events
    from the same task yields the same result (`replay_append`).

    Guards, in order: terminal states refuse everything; the target must
    be allowed by the closed graph (except `requestCancel`, which keeps
    the state and only sets the flag); declared budget charges must fit
    (accounting only — not measured consumption); `start` assigns the
    next attempt identity; `finishExecution` is running-only (an
    execution that finishes was running; the graph's preflight
    needs-input/refused/failed edges have no event in this kernel);
    `verify` is verifying-only and requires a successful execution
    record for this task, naming its exact attempt, with a verifier
    numerically distinct from the executor. `preflight` re-checks
    capability consistency before availability. -/
def step (snapshot : List CapabilityRecord) (t : Task) (e : Event) :
    Except Refusal Task :=
  if t.state.isTerminal then
    .error (.terminalState t.state)
  else
    match e with
    | .requestCancel => .ok { t with cancelRequested := true }
    | .preflight =>
      if allowed t.state .preflight then
        match t.required.find?
            (fun cap => !snapshotConsistentFor snapshot cap) with
        | some cap => .error (.contradictoryCapability cap)
        | none =>
          match t.required.find?
              (fun cap => !snapshotAvailable snapshot cap) with
          | some cap => .error (.capabilityUnavailable cap)
          | none => .ok { t with state := .preflight }
      else .error (.invalidTransition t.state .preflight)
    | .start executor cost =>
      if allowed t.state .running then
        match t.budget.charge cost with
        | some b => .ok { t with state := .running, budget := b,
                                  executor := some executor,
                                  attempts := t.attempts + 1 }
        | none => .error .budgetExhausted
      else .error (.invalidTransition t.state .running)
    | .finishExecution disposition cost =>
      let target := Event.target (.finishExecution disposition cost) t.state
      if t.state ≠ .running then
        .error (.invalidTransition t.state target)
      else if allowed t.state target then
        match t.executor, t.budget.charge cost with
        | some executor, some b =>
          .ok { t with state := target, budget := b,
                       execution := some ⟨t.id, executor, ⟨t.attempts⟩,
                                          disposition, cost⟩,
                       outcome := outcomeOfDisposition disposition }
        | _, none => .error .budgetExhausted
        | none, _ => .error .noSuccessfulExecution
      else .error (.invalidTransition t.state target)
    | .verify verifier attempt disposition =>
      let target :=
        Event.target (.verify verifier attempt disposition) t.state
      if t.state ≠ .verifying then
        .error (.invalidTransition t.state target)
      else if allowed t.state target then
        match t.execution with
        | some rec =>
          if rec.taskId ≠ t.id then .error .identityMismatch
          else if rec.disposition ≠ .succeeded then
            .error .noSuccessfulExecution
          else if attempt ≠ rec.attempt then
            .error (.staleAttempt rec.attempt attempt)
          else if rec.executor.raw = verifier.raw then
            .error .executorVerifierSame
          else
            .ok { t with state := target,
                         verification :=
                           some ⟨t.id, rec.executor, verifier, rec.attempt,
                                 disposition⟩,
                         outcome :=
                           if disposition = .accepted
                           then some .completedVerified
                           else if disposition = .refused
                           then some .refused else some .failed }
        | none => .error .noSuccessfulExecution
      else .error (.invalidTransition t.state target)
    | .resumeVerification =>
      if allowed t.state .verifying then
        match t.execution with
        | some rec =>
          if rec.taskId = t.id ∧ rec.disposition = .succeeded ∧
              rec.attempt.raw = t.attempts ∧
              t.executor = some rec.executor then
            .ok { t with state := .verifying, outcome := none }
          else .error .noSuccessfulExecution
        | none => .error .noSuccessfulExecution
      else .error (.invalidTransition t.state .verifying)
    | .cancel =>
      if allowed t.state .cancelled then
        .ok { t with state := .cancelled, cancelRequested := true,
                     outcome := some .cancelled }
      else .error (.invalidTransition t.state .cancelled)
    | _ =>
      let target := e.target t.state
      if allowed t.state target then
        .ok { t with state := target,
                     outcome :=
                       if target = .failed then some .failed
                       else if target = .refused then some .refused
                       else if target = .statusUnknown
                       then some .statusUnknown
                       else if target = .queued then none
                       else t.outcome }
      else .error (.invalidTransition t.state target)

/-- Terminal states are preserved: no event moves a terminal task. -/
theorem step_terminal_refuses {snapshot : List CapabilityRecord}
    {t : Task} (h : t.state.isTerminal = true) (e : Event) :
    step snapshot t e = .error (.terminalState t.state) := by
  unfold step
  rw [if_pos h]

/-- Identity, provenance, initial budget, and requirements are preserved
    by every successful step. -/
theorem step_preserves_identity {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t') :
    t'.id = t.id ∧ t'.provenance = t.provenance ∧
    t'.initialBudget = t.initialBudget ∧ t'.required = t.required := by
  unfold step at h
  split at h
  · contradiction
  · cases e <;> simp only [] at h <;> (repeat' split at h) <;> cases h <;> simp_all

/-- Remaining budget never increases. -/
theorem step_budget_nonincrease {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t') :
    t'.budget.steps ≤ t.budget.steps ∧
    t'.budget.wallSeconds ≤ t.budget.wallSeconds ∧
    t'.budget.costMicro ≤ t.budget.costMicro := by
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | start executor cost =>
      simp only [] at h
      split at h
      · split at h
        · rename_i b hb
          injection h with h'; subst h'
          have h1 := Budget.charge_steps_add hb
          have h2 := Budget.charge_wall_add hb
          have h3 := Budget.charge_cost_add hb
          dsimp only
          exact ⟨by omega, by omega, by omega⟩
        · contradiction
      · contradiction
    | finishExecution disposition cost =>
      simp only [] at h
      split at h
      · contradiction
      · split at h
        · split at h
          · rename_i executor b _ hb
            injection h with h'; subst h'
            have h1 := Budget.charge_steps_add hb
            have h2 := Budget.charge_wall_add hb
            have h3 := Budget.charge_cost_add hb
            dsimp only
            exact ⟨by omega, by omega, by omega⟩
          · contradiction
          · contradiction
        · contradiction
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;> simp_all

/-- Every successful state-changing step follows the closed graph;
    `requestCancel` is the only same-state step. -/
theorem step_allowed_or_same {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t') :
    allowed t.state t'.state = true ∨ t'.state = t.state := by
  unfold step at h
  split at h
  · contradiction
  · cases e <;> simp only [] at h <;> (repeat' split at h) <;> cases h <;> simp_all [Event.target]

/-- Invalid transitions are refused with a typed refusal naming both
    states. (For events whose target depends only on the event.) -/
theorem step_invalid_refused {snapshot : List CapabilityRecord}
    {t : Task} {e : Event}
    (hterm : t.state.isTerminal = false)
    (hnot : e ≠ .requestCancel)
    (hbad : allowed t.state (e.target t.state) = false) :
    ∃ r, step snapshot t e = .error r := by
  unfold step
  rw [if_neg (by simp [hterm])]
  cases e with
  | requestCancel => contradiction
  | preflight =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [hbad])]
    exact ⟨.invalidTransition t.state .preflight, rfl⟩
  | start executor cost =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [hbad])]
    exact ⟨.invalidTransition t.state .running, rfl⟩
  | finishExecution disposition cost =>
    dsimp only
    by_cases hs : t.state = .running
    · rw [hs] at hbad
      cases disposition <;> simp [Event.target, allowed] at hbad
    · rw [if_pos hs]
      exact ⟨.invalidTransition t.state
        (Event.target (.finishExecution disposition cost) t.state), rfl⟩
  | verify verifier attempt disposition =>
    dsimp only
    by_cases hs : t.state = .verifying
    · rw [hs] at hbad
      cases disposition <;> simp [Event.target, allowed] at hbad
    · rw [if_pos hs]
      exact ⟨.invalidTransition t.state
        (Event.target (.verify verifier attempt disposition) t.state),
        rfl⟩
  | resumeVerification =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [hbad])]
    exact ⟨.invalidTransition t.state .verifying, rfl⟩
  | cancel =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [hbad])]
    exact ⟨.invalidTransition t.state .cancelled, rfl⟩
  | enqueue =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [Event.target, hbad])]
    exact ⟨.invalidTransition t.state .queued, rfl⟩
  | provideInput =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [Event.target, hbad])]
    exact ⟨.invalidTransition t.state .queued, rfl⟩
  | markUnknown =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [Event.target, hbad])]
    exact ⟨.invalidTransition t.state .statusUnknown, rfl⟩
  | requeue =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [Event.target, hbad])]
    exact ⟨.invalidTransition t.state .queued, rfl⟩
  | refuse =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [Event.target, hbad])]
    exact ⟨.invalidTransition t.state .refused, rfl⟩
  | fail =>
    simp only [Event.target] at hbad
    dsimp only
    rw [if_neg (by simp [Event.target, hbad])]
    exact ⟨.invalidTransition t.state .failed, rfl⟩

/-- Completion is reachable in one step only through an accepted
    verification, naming the exact attempt, by a verifier numerically
    distinct from the executor, on a successful execution record for
    this task. Executor success alone lands in `verifying`, never
    `completed`. Distinct numeric identities model seat separation;
    they do not establish actual independence. -/
theorem step_completed_only_via_verify {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t')
    (hc : t'.state = .completed) :
    ∃ verifier rec, e = .verify verifier rec.attempt .accepted ∧
      t.state = .verifying ∧
      t.execution = some rec ∧ rec.taskId = t.id ∧
      rec.disposition = .succeeded ∧ rec.executor.raw ≠ verifier.raw ∧
      t'.verification =
        some ⟨t.id, rec.executor, verifier, rec.attempt, .accepted⟩ := by
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | verify verifier attempt disposition =>
      simp only [] at h
      split at h
      · contradiction
      · rename_i hstate
        split at h
        · rename_i hallowed
          split at h
          · rename_i rec hrec
            split at h
            · contradiction
            · split at h
              · contradiction
              · split at h
                · contradiction
                · split at h
                  · contradiction
                  · rename_i hid hdisp hattempt hne
                    injection h with h'
                    subst h'
                    simp only [] at hc
                    have hd : disposition = .accepted := by
                      cases disposition <;> simp_all [Event.target]
                    subst hd
                    have ha : attempt = rec.attempt := by
                      simpa using hattempt
                    subst ha
                    refine ⟨verifier, rec, rfl, ?_, hrec, ?_, ?_, hne,
                      rfl⟩
                    · simpa using hstate
                    · simpa using hid
                    · simpa using hdisp
          · contradiction
        · contradiction
    | finishExecution disposition cost =>
      simp only [] at h
      split at h
      · contradiction
      · split at h
        · split at h
          · injection h with h'
            subst h'
            exact absurd hc (finish_target_ne_completed disposition cost
              t.state)
          · contradiction
          · contradiction
        · contradiction
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal]

/-- Executor success enters `verifying`, not `completed`. -/
theorem executor_success_not_completed {snapshot : List CapabilityRecord}
    {t t' : Task} {cost : Budget}
    (h : step snapshot t (.finishExecution .succeeded cost) = .ok t') :
    t'.state = .verifying ∧ t'.state ≠ .completed ∧
    t'.verification = t.verification := by
  unfold step at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · contradiction
    · split at h
      · split at h
        · injection h with h'; subst h'
          exact ⟨rfl, by simp [Event.target], rfl⟩
        · contradiction
        · contradiction
      · contradiction

/-- Cancellation is distinct from failure in both state and outcome. -/
theorem cancel_distinct {snapshot : List CapabilityRecord}
    {t t' : Task} (h : step snapshot t .cancel = .ok t') :
    t'.state = .cancelled ∧ t'.outcome = some .cancelled ∧
    t'.state ≠ .failed := by
  unfold step at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · injection h with h'; subst h'
      exact ⟨rfl, rfl, by simp⟩
    · contradiction

/-- Unknown status is distinct from confirmed failure, and is recoverable
    (the graph allows `statusUnknown → queued / verifying`). -/
theorem unknown_distinct_and_recoverable :
    allowed .statusUnknown .queued = true ∧
    allowed .statusUnknown .verifying = true ∧
    TaskState.statusUnknown.isTerminal = false ∧
    TaskState.statusUnknown ≠ TaskState.failed :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- The cancellation flag is monotonic: once requested, no step clears
    it. -/
theorem cancelRequested_monotonic {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t')
    (hc : t.cancelRequested = true) : t'.cancelRequested = true := by
  unfold step at h
  split at h
  · contradiction
  · cases e <;> simp only [] at h <;> (repeat' split at h) <;> cases h <;> simp_all

/-- A successful step starts from a non-terminal state. -/
theorem step_nonterminal {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t') :
    t.state.isTerminal = false := by
  cases hst : t.state.isTerminal with
  | true =>
    rw [step_terminal_refuses hst] at h
    contradiction
  | false => rfl

/-- Well-formedness puts any verification record only on terminal
    tasks, so a non-terminal well-formed task has none yet. -/
theorem Task.WellFormed.verification_none {t : Task} (hwf : t.WellFormed)
    (hterm : t.state.isTerminal = false) : t.verification = none := by
  obtain ⟨-, -, -, -, hver, -, -, -, -, -⟩ := hwf
  cases hv : t.verification with
  | none => rfl
  | some v =>
    cases he : t.execution with
    | none =>
      rw [hv, he] at hver
      exact absurd hver (by simp)
    | some rec =>
      rw [hv, he] at hver
      obtain ⟨hterm', -⟩ := hver
      rw [hterm] at hterm'
      contradiction

theorem allowed_preflight_iff {s : TaskState} :
    allowed s .preflight = true ↔ s = .queued := by
  cases s <;> decide

theorem allowed_running_iff {s : TaskState} :
    allowed s .running = true ↔ s = .preflight := by
  cases s <;> decide

private theorem step_wf_execution {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    (match t'.execution with
     | none => True
     | some rec => rec.taskId = t'.id ∧ 0 < rec.attempt.raw ∧
         rec.attempt.raw ≤ t'.attempts) := by
  obtain ⟨-, -, -, hexec, -, hrun, -, -, -, -⟩ := hwf
  cases he : t.execution with
  | none =>
    rw [he] at hexec
    unfold step at h
    split at h
    · contradiction
    · cases e <;> simp only [] at h <;> (repeat' split at h) <;>
        cases h <;> simp_all [Event.target] <;> omega
  | some rec =>
    rw [he] at hexec
    obtain ⟨hid, hpos, hle⟩ := hexec
    unfold step at h
    split at h
    · contradiction
    · cases e <;> simp only [] at h <;> (repeat' split at h) <;>
        cases h <;> simp_all [Event.target] <;> omega

private theorem step_wf_verification {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    (match t'.verification, t'.execution with
     | none, _ => True
     | some v, some rec =>
         t'.state.isTerminal = true ∧ v.taskId = t'.id ∧
         v.attempt = rec.attempt ∧ v.executor = rec.executor ∧
         v.verifier.raw ≠ rec.executor.raw
     | some _, none => False) := by
  have hver_none := hwf.verification_none (step_nonterminal h)
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | finishExecution disposition cost =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal]
    | verify verifier attempt disposition =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal] <;>
        exact Ne.symm (by assumption)
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal]

private theorem step_wf_running {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    (t'.state = .running ∨ t'.state = .verifying) →
      t'.executor.isSome = true ∧ 0 < t'.attempts := by
  obtain ⟨-, -, -, hexec, -, hrun, -, -, -, -⟩ := hwf
  cases he : t.execution with
  | none =>
    rw [he] at hexec
    unfold step at h
    split at h
    · contradiction
    · cases e <;> simp only [] at h <;> (repeat' split at h) <;>
        cases h <;> simp_all [Event.target] <;> omega
  | some rec =>
    rw [he] at hexec
    obtain ⟨hid, hpos, hle⟩ := hexec
    unfold step at h
    split at h
    · contradiction
    · cases e <;> simp only [] at h <;> (repeat' split at h) <;>
        cases h <;> simp_all [Event.target] <;> omega

private theorem step_wf_verifying {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    t'.state = .verifying →
      (match t'.execution with
       | some rec => rec.disposition = .succeeded ∧
           t'.executor = some rec.executor ∧
           rec.attempt.raw = t'.attempts
       | none => False) := by
  obtain ⟨-, -, -, -, -, -, hverifying, -, -, -⟩ := hwf
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | finishExecution disposition cost =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;> simp_all [Event.target]
    | verify verifier attempt disposition =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;> simp_all [Event.target]
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;>
        simp_all [Event.target]

private theorem step_wf_completed {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    t'.state = .completed →
      (match t'.execution, t'.verification with
       | some rec, some v =>
           rec.disposition = .succeeded ∧ v.disposition = .accepted ∧
           v.attempt = rec.attempt ∧ v.verifier.raw ≠ rec.executor.raw
       | _, _ => False) ∧
      t'.outcome = some .completedVerified := by
  have hver_none := hwf.verification_none (step_nonterminal h)
  have hterm := step_nonterminal h
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | finishExecution disposition cost =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal]
    | verify verifier attempt disposition =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal] <;>
        exact Ne.symm (by assumption)
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal] <;>
        (intro hs; rw [hs] at hterm; simp at hterm)

private theorem step_wf_outcome {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    (t'.outcome = none) ↔
      t'.state = .submitted ∨ t'.state = .queued ∨
      t'.state = .preflight ∨ t'.state = .running ∨
      t'.state = .verifying := by
  obtain ⟨-, -, -, -, -, -, -, -, houtcome, -⟩ := hwf
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | finishExecution disposition cost =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, outcomeOfDisposition,
          allowed_preflight_iff, allowed_running_iff]
    | verify verifier attempt disposition =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, outcomeOfDisposition,
          allowed_preflight_iff, allowed_running_iff]
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, outcomeOfDisposition,
          allowed_preflight_iff, allowed_running_iff]

private theorem step_wf_cancelled {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (_hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') :
    t'.state = .cancelled →
      t'.cancelRequested = true ∧ t'.outcome = some .cancelled := by
  have hterm := step_nonterminal h
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | finishExecution disposition cost =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal]
    | verify verifier attempt disposition =>
      cases disposition <;> simp only [] at h <;>
        (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal]
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;>
        simp_all [Event.target, TaskState.isTerminal] <;>
        (intro hs; rw [hs] at hterm; simp [TaskState.isTerminal] at hterm)

/-- Every successful step preserves task well-formedness. Together with
    `admit_wellFormed`, every task reachable through the kernel API is
    well-formed; hand-constructed ill-formed tasks exist (the structure
    is public) but no admission or transition produces one. -/
theorem step_preserves_wellFormed {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (hwf : t.WellFormed)
    (h : step snapshot t e = .ok t') : t'.WellFormed := by
  have hwf' := hwf
  obtain ⟨hb1, hb2, hb3, -, -, -, -, -, -, -⟩ := hwf'
  have hbud := step_budget_nonincrease h
  have hid := step_preserves_identity h
  have hinit : t'.initialBudget = t.initialBudget := hid.2.2.1
  have hinit1 : t'.initialBudget.steps = t.initialBudget.steps := by
    rw [hinit]
  have hinit2 : t'.initialBudget.wallSeconds =
      t.initialBudget.wallSeconds := by rw [hinit]
  have hinit3 : t'.initialBudget.costMicro =
      t.initialBudget.costMicro := by rw [hinit]
  refine ⟨by omega, by omega, by omega, step_wf_execution hwf h,
    step_wf_verification hwf h, step_wf_running hwf h,
    step_wf_verifying hwf h, step_wf_completed hwf h,
    step_wf_outcome hwf h, step_wf_cancelled hwf h⟩

/-- Deterministic replay of pure transitions. -/
def replay (snapshot : List CapabilityRecord) (t : Task) :
    List Event → Except Refusal Task
  | [] => .ok t
  | e :: rest =>
    match step snapshot t e with
    | .ok t' => replay snapshot t' rest
    | .error r => .error r

theorem replay_append (snapshot : List CapabilityRecord) (t : Task)
    (a b : List Event) :
    replay snapshot t (a ++ b) =
      match replay snapshot t a with
      | .ok t' => replay snapshot t' b
      | .error r => .error r := by
  induction a generalizing t with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, replay]
    cases hstep : step snapshot t e with
    | ok t' => exact ih t'
    | error r => rfl

/-- Replay preserves well-formedness. -/
theorem replay_preserves_wellFormed {snapshot : List CapabilityRecord}
    {t t' : Task} {events : List Event} (hwf : t.WellFormed)
    (h : replay snapshot t events = .ok t') : t'.WellFormed := by
  induction events generalizing t with
  | nil =>
    simp only [replay] at h
    injection h with h'
    subst h'
    exact hwf
  | cons e rest ih =>
    simp only [replay] at h
    cases hstep : step snapshot t e with
    | ok t'' =>
      rw [hstep] at h
      exact ih (step_preserves_wellFormed hwf hstep) h
    | error r =>
      rw [hstep] at h
      contradiction

/-- Verification status carried by a receipt. `unverified` is the status
    of every receipt whose task has no accepted verification record. -/
inductive VerificationStatus where
  | unverified
  | verifiedBy (verifier : VerifierId) (attempt : AttemptId)
  | verificationRefused (verifier : VerifierId) (attempt : AttemptId)
  | verificationFailed (verifier : VerifierId) (attempt : AttemptId)
  deriving DecidableEq, Repr

/-- An execution receipt, carrying the attempt identity of the execution
    it reports. Existence of a receipt establishes nothing by itself. -/
structure Receipt where
  taskId : TaskId
  state : TaskState
  outcome : Option Outcome
  attempt : Option AttemptId
  execution : Option ExecutionRecord
  verification : VerificationStatus
  provenance : Provenance
  authorityEffect : AuthorityEffect
  deriving DecidableEq, Repr

def receiptOf (t : Task) : Receipt :=
  ⟨t.id, t.state, t.outcome, t.execution.map ExecutionRecord.attempt,
   t.execution,
   match t.verification with
   | some v =>
     match v.disposition with
     | .accepted => .verifiedBy v.verifier v.attempt
     | .refused => .verificationRefused v.verifier v.attempt
     | .failed => .verificationFailed v.verifier v.attempt
   | none => .unverified,
   t.provenance, .none⟩

theorem receipt_authority_none (t : Task) :
    (receiptOf t).authorityEffect = .none := rfl

/-- A receipt for a task with no verification record is unverified,
    however successful the execution was. -/
theorem receipt_unverified_without_verification {t : Task}
    (h : t.verification = none) :
    (receiptOf t).verification = .unverified := by
  unfold receiptOf
  rw [h]

/-- Internal-consistency check: does this receipt exactly match the
    modeled task record? A fabricated receipt — including one claiming
    `verifiedBy` — does not check against a task carrying no such
    verification. Scope, stated plainly: both objects live in the pure
    model, so a successful check establishes consistency within the
    model only. It does not establish that execution occurred, that an
    external verifier validated any result, or that the modeled task
    record itself is authentic; that requires the external custody /
    event-chain adapters, which fail closed here. -/
def checkReceipt (t : Task) (r : Receipt) : Bool :=
  r == receiptOf t

theorem checkReceipt_sound {t : Task} {r : Receipt}
    (h : checkReceipt t r = true) : r = receiptOf t := by
  unfold checkReceipt at h
  exact beq_iff_eq.mp h

/-- If a checked receipt claims verification, the task itself carries an
    accepted verification record by that verifier. Caller-asserted receipt
    fields alone never authorize this conclusion; the receipt must first
    bind to the modeled task record via `checkReceipt` — a consistency
    statement inside the pure model, not evidence about the world.
    (That the verifier differs numerically from the executor, named the
    exact attempt, and that completion was reached only through this
    verification, is `step_completed_only_via_verify`.) -/
theorem checked_verified_receipt {t : Task} {r : Receipt}
    {v : VerifierId} {a : AttemptId}
    (hcheck : checkReceipt t r = true)
    (hver : r.verification = .verifiedBy v a) :
    ∃ vrec, t.verification = some vrec ∧ vrec.disposition = .accepted ∧
      vrec.verifier = v ∧ vrec.attempt = a := by
  have hr : r = receiptOf t := checkReceipt_sound hcheck
  subst hr
  unfold receiptOf at hver
  simp only [] at hver
  cases hv : t.verification with
  | none => simp [hv] at hver
  | some vrec =>
    cases hd : vrec.disposition with
    | accepted =>
      simp [hv, hd] at hver
      exact ⟨vrec, rfl, hd, hver.1, hver.2⟩
    | refused => simp [hv, hd] at hver
    | failed => simp [hv, hd] at hver

end OEOS
