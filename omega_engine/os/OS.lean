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
  * receipt existence versus receipt verification (`checkReceipt` binds a
    receipt to the exact task record; a fabricated receipt does not verify);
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

/-- Verifier identity (the seat that independently verified execution). -/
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

/-- Resource budget. Exact naturals only; no floating point anywhere. -/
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

/-- Look up availability of a capability in a snapshot. Absence from the
    snapshot is unavailability, never assumed availability. -/
def snapshotAvailable (snapshot : List CapabilityRecord)
    (cap : HostCapability) : Bool :=
  snapshot.any fun r => r.capability == cap && r.available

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

/-- What an independent verifier reports about an exact execution record. -/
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
  | queueFull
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

/-- Record of one execution, bound to the exact task and executor. -/
structure ExecutionRecord where
  taskId : TaskId
  executor : ExecutorId
  disposition : ExecutionDisposition
  charged : Budget
  deriving DecidableEq, Repr

/-- Record of one verification, bound to the exact task, executor, and
    verifier. Only a `VerificationRecord` with `accepted`, produced by the
    `verify` event on a `verifying` task, can complete a task. -/
structure VerificationRecord where
  taskId : TaskId
  executor : ExecutorId
  verifier : VerifierId
  disposition : VerificationDisposition
  deriving DecidableEq, Repr

/-- A governed task. `budget` is remaining budget; `initialBudget` is the
    admitted ceiling and never changes. -/
structure Task where
  id : TaskId
  state : TaskState
  initialBudget : Budget
  budget : Budget
  required : List HostCapability
  mutating : Bool
  provenance : Provenance
  executor : Option ExecutorId
  cancelRequested : Bool
  execution : Option ExecutionRecord
  verification : Option VerificationRecord
  outcome : Option Outcome
  deriving DecidableEq, Repr

/-- A typed admission request. -/
structure Request where
  id : TaskId
  budget : Budget
  required : List HostCapability
  mutating : Bool
  provenance : Provenance
  deriving DecidableEq, Repr

/-- Admission: every required capability must be available (not merely
    registered) in the snapshot. Admission grants no semantic authority. -/
def admit (snapshot : List CapabilityRecord) (req : Request) :
    Except Refusal Task :=
  match req.required.find? (fun cap => !snapshotAvailable snapshot cap) with
  | some cap => .error (.capabilityUnavailable cap)
  | none =>
    .ok ⟨req.id, .submitted, req.budget, req.budget, req.required,
         req.mutating, req.provenance, none, false, none, none, none⟩

theorem admit_refuses_unavailable {snapshot : List CapabilityRecord}
    {req : Request} {cap : HostCapability}
    (hmem : cap ∈ req.required)
    (hun : snapshotAvailable snapshot cap = false) :
    ∃ c, admit snapshot req = .error (.capabilityUnavailable c) := by
  unfold admit
  match h : req.required.find? (fun cap => !snapshotAvailable snapshot cap) with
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
  · injection h with h'
    subst h'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Bounded FIFO queue of task ids. Enqueue never evicts an older task. -/
structure Queue where
  capacity : Nat
  entries : List TaskId
  deriving DecidableEq, Repr

def Queue.enqueue (q : Queue) (id : TaskId) : Except Refusal Queue :=
  if q.entries.length < q.capacity then
    .ok ⟨q.capacity, q.entries ++ [id]⟩
  else
    .error .queueFull

theorem enqueue_preserves_existing {q q' : Queue} {id : TaskId}
    (h : q.enqueue id = .ok q') :
    ∃ suffix, q'.entries = q.entries ++ suffix := by
  unfold Queue.enqueue at h
  split at h
  · injection h with h'
    subst h'
    exact ⟨[id], rfl⟩
  · contradiction

theorem enqueue_full_refuses {q : Queue} {id : TaskId}
    (h : q.capacity ≤ q.entries.length) :
    q.enqueue id = .error .queueFull := by
  unfold Queue.enqueue
  rw [if_neg (by omega)]

/-- Events that can be applied to a task. Every state change goes through
    `step`; there is no other constructor of a changed task in the kernel
    API. -/
inductive Event where
  | enqueue
  | preflight
  | start (executor : ExecutorId) (cost : Budget)
  | finishExecution (disposition : ExecutionDisposition) (cost : Budget)
  | verify (verifier : VerifierId) (disposition : VerificationDisposition)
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
  | .verify _ .accepted => .completed
  | .verify _ .refused => .refused
  | .verify _ .failed => .failed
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
    the state and only sets the flag); budget charges must fit; `verify`
    requires a successful execution record for this exact task and a
    verifier distinct from the executor. -/
def step (snapshot : List CapabilityRecord) (t : Task) (e : Event) :
    Except Refusal Task :=
  if t.state.isTerminal then
    .error (.terminalState t.state)
  else
    match e with
    | .requestCancel => .ok { t with cancelRequested := true }
    | .preflight =>
      if allowed t.state .preflight then
        match t.required.find? (fun cap => !snapshotAvailable snapshot cap) with
        | some cap => .error (.capabilityUnavailable cap)
        | none => .ok { t with state := .preflight }
      else .error (.invalidTransition t.state .preflight)
    | .start executor cost =>
      if allowed t.state .running then
        match t.budget.charge cost with
        | some b => .ok { t with state := .running, budget := b,
                                  executor := some executor }
        | none => .error .budgetExhausted
      else .error (.invalidTransition t.state .running)
    | .finishExecution disposition cost =>
      let target := Event.target (.finishExecution disposition cost) t.state
      if allowed t.state target then
        match t.executor, t.budget.charge cost with
        | some executor, some b =>
          .ok { t with state := target, budget := b,
                       execution := some ⟨t.id, executor, disposition, cost⟩,
                       outcome := outcomeOfDisposition disposition }
        | _, none => .error .budgetExhausted
        | none, _ => .error .noSuccessfulExecution
      else .error (.invalidTransition t.state target)
    | .verify verifier disposition =>
      let target := Event.target (.verify verifier disposition) t.state
      if allowed t.state target then
        match t.execution with
        | some rec =>
          if rec.taskId ≠ t.id then .error .identityMismatch
          else if rec.disposition ≠ .succeeded then
            .error .noSuccessfulExecution
          else if rec.executor.raw = verifier.raw then
            .error .executorVerifierSame
          else
            .ok { t with state := target,
                         verification :=
                           some ⟨t.id, rec.executor, verifier, disposition⟩,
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
          if rec.taskId = t.id ∧ rec.disposition = .succeeded then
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
    rw [if_neg (by simp [hbad])]
    exact ⟨.invalidTransition t.state (Event.target (.finishExecution disposition cost) t.state), rfl⟩
  | verify verifier disposition =>
    dsimp only
    rw [if_neg (by simp [hbad])]
    exact ⟨.invalidTransition t.state (Event.target (.verify verifier disposition) t.state), rfl⟩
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
    verification by a verifier distinct from the executor, on an exact
    successful execution record for this task. Executor success alone
    lands in `verifying`, never `completed`. -/
theorem step_completed_only_via_verify {snapshot : List CapabilityRecord}
    {t t' : Task} {e : Event} (h : step snapshot t e = .ok t')
    (hc : t'.state = .completed) :
    ∃ verifier, e = .verify verifier .accepted ∧
      t.state = .verifying ∧
      ∃ rec, t.execution = some rec ∧ rec.taskId = t.id ∧
        rec.disposition = .succeeded ∧ rec.executor.raw ≠ verifier.raw ∧
        t'.verification =
          some ⟨t.id, rec.executor, verifier, .accepted⟩ := by
  unfold step at h
  split at h
  · contradiction
  · cases e with
    | verify verifier disposition =>
      simp only [] at h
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
              · rename_i hid hdisp hne
                injection h with h'; subst h'
                simp only [] at hc
                have hd : disposition = .accepted := by
                  cases disposition <;> simp_all [Event.target]
                subst hd
                refine ⟨verifier, rfl, ?_, rec, hrec, ?_, ?_, ?_, rfl⟩
                · have := completed_only_from_verifying (s := t.state)
                  simp only [Event.target] at hallowed
                  exact this hallowed
                · simpa using hid
                · simpa using hdisp
                · exact hne
        · contradiction
      · contradiction
    | _ =>
      simp only [] at h <;> (repeat' split at h) <;> cases h <;> simp_all [Event.target, TaskState.isTerminal, finish_target_ne_completed] <;> exact absurd hc (finish_target_ne_completed _ _ _)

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

/-- Verification status carried by a receipt. `unverified` is the status
    of every receipt whose task has no accepted verification record. -/
inductive VerificationStatus where
  | unverified
  | verifiedBy (verifier : VerifierId)
  | verificationRefused (verifier : VerifierId)
  | verificationFailed (verifier : VerifierId)
  deriving DecidableEq, Repr

/-- An execution receipt. Existence of a receipt establishes nothing by
    itself: `checkReceipt` must bind it to the exact task record. -/
structure Receipt where
  taskId : TaskId
  state : TaskState
  outcome : Option Outcome
  execution : Option ExecutionRecord
  verification : VerificationStatus
  provenance : Provenance
  authorityEffect : AuthorityEffect
  deriving DecidableEq, Repr

def receiptOf (t : Task) : Receipt :=
  ⟨t.id, t.state, t.outcome, t.execution,
   match t.verification with
   | some v =>
     match v.disposition with
     | .accepted => .verifiedBy v.verifier
     | .refused => .verificationRefused v.verifier
     | .failed => .verificationFailed v.verifier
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

/-- Bind a receipt to the exact task record. A fabricated receipt —
    including one claiming `verifiedBy` — does not check against a task
    that was not actually verified. -/
def checkReceipt (t : Task) (r : Receipt) : Bool :=
  r == receiptOf t

theorem checkReceipt_sound {t : Task} {r : Receipt}
    (h : checkReceipt t r = true) : r = receiptOf t := by
  unfold checkReceipt at h
  exact beq_iff_eq.mp h

/-- If a checked receipt claims verification, the task itself carries an
    accepted verification record by that verifier. Caller-asserted receipt
    fields alone never authorize this conclusion; the receipt must first
    bind to the exact task record via `checkReceipt`. (That the verifier
    differs from the executor, and that completion was reached only
    through this verification, is `step_completed_only_via_verify`.) -/
theorem checked_verified_receipt {t : Task} {r : Receipt} {v : VerifierId}
    (hcheck : checkReceipt t r = true)
    (hver : r.verification = .verifiedBy v) :
    ∃ vrec, t.verification = some vrec ∧ vrec.disposition = .accepted ∧
      vrec.verifier = v := by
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
      exact ⟨vrec, rfl, hd, hver⟩
    | refused => simp [hv, hd] at hver
    | failed => simp [hv, hd] at hver

end OEOS
