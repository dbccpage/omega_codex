/-
  OEOS Reconstruction 001 — executable fixture tests.

  Demonstrates: typed request → admission → bounded execution →
  verification disposition → typed outcome → receipt, plus negative
  controls that must refuse. Every check asserts an expected value; any
  mismatch prints FAIL and the process exits nonzero. Deterministic,
  harmless fixture operations only: no live model calls, no database, no
  HTTP, no shell, no filesystem mutation.
-/

import OS

open OEOS

/-- A capability snapshot where `spawnProcess` and `clock` are fully
    available, and `providerCall` is merely registered. -/
def snapshot : List CapabilityRecord :=
  [⟨.spawnProcess, .observedTrue, .observedTrue, .observedTrue,
    .observedTrue, .observedTrue⟩,
   ⟨.clock, .observedTrue, .observedTrue, .observedTrue,
    .observedTrue, .observedTrue⟩,
   ⟨.providerCall, .observedTrue, .unknown, .unknown, .unknown, .unknown⟩]

def fixtureRequest : Request :=
  ⟨⟨1⟩, ⟨10, 60, 1000⟩, [.spawnProcess, .clock], false,
   ⟨.fixture, 42⟩⟩

def mustOk {α : Type} : Except Refusal α → Option α
  | .ok a => some a
  | .error _ => none

/-- Assert an exact typed refusal (no string matching). -/
def isError {α : Type} (e : Except Refusal α) (r : Refusal) : Bool :=
  match e with
  | .error r' => decide (r' = r)
  | .ok _ => false

/-- The happy path as a pure computation, so tests can assert on it. -/
def happyPath : Except Refusal Task := do
  let t ← admit snapshot fixtureRequest
  let t ← step snapshot t .enqueue
  let t ← step snapshot t .preflight
  let t ← step snapshot t (.start ⟨7⟩ ⟨1, 1, 10⟩)
  let t ← step snapshot t (.finishExecution .succeeded ⟨2, 3, 20⟩)
  step snapshot t (.verify ⟨9⟩ .accepted)

/-- Executor success alone: resting in `verifying`, receipt unverified. -/
def unverifiedPath : Except Refusal Task := do
  let t ← admit snapshot fixtureRequest
  let t ← step snapshot t .enqueue
  let t ← step snapshot t .preflight
  let t ← step snapshot t (.start ⟨7⟩ ⟨1, 1, 10⟩)
  step snapshot t (.finishExecution .succeeded ⟨2, 3, 20⟩)

structure Check where
  name : String
  passed : Bool

def checks : List Check :=
  let happy := mustOk happyPath
  let unverified := mustOk unverifiedPath
  [ ⟨"admission+execution+verification completes",
      happy.map (fun t => t.state == .completed) == some true⟩,
    ⟨"verified outcome is completedVerified",
      happy.map (fun t => t.outcome == some .completedVerified) == some true⟩,
    ⟨"budget charged exactly (10-1-2 steps, 60-1-3 wall, 1000-10-20 cost)",
      happy.map (fun t => t.budget == ⟨7, 56, 970⟩) == some true⟩,
    ⟨"receipt of completed task is verifiedBy the verifier",
      happy.map (fun t => (receiptOf t).verification == .verifiedBy ⟨9⟩)
        == some true⟩,
    ⟨"receipt authority effect is none",
      happy.map (fun t => (receiptOf t).authorityEffect == .none)
        == some true⟩,
    ⟨"executor success alone rests in verifying, not completed",
      unverified.map (fun t => t.state == .verifying) == some true⟩,
    ⟨"unverified receipt does not count as verified",
      unverified.map (fun t => (receiptOf t).verification == .unverified)
        == some true⟩,
    ⟨"fabricated verified receipt fails checkReceipt against unverified task",
      unverified.map (fun t =>
        checkReceipt t { receiptOf t with
          verification := .verifiedBy ⟨9⟩, state := .completed } == false)
        == some true⟩,
    ⟨"genuine receipt passes checkReceipt",
      happy.map (fun t => checkReceipt t (receiptOf t)) == some true⟩,
    ⟨"invalid transition submitted->running refused",
      isError (match admit snapshot fixtureRequest with
       | .ok t => step snapshot t (.start ⟨7⟩ ⟨1, 1, 1⟩)
       | .error r => .error r)
        (.invalidTransition .submitted .running)⟩,
    ⟨"terminal task refuses every event",
      happy.map (fun t =>
        isError (step snapshot t .cancel) (.terminalState .completed))
        == some true⟩,
    ⟨"budget exhaustion at start is a typed refusal",
      isError (match admit snapshot { fixtureRequest with budget := ⟨0, 60, 1000⟩ } with
       | .ok t =>
         match step snapshot t .enqueue with
         | .ok t =>
           match step snapshot t .preflight with
           | .ok t => step snapshot t (.start ⟨7⟩ ⟨1, 1, 1⟩)
           | .error r => .error r
         | .error r => .error r
       | .error r => .error r) .budgetExhausted⟩,
    ⟨"registered-but-unavailable capability refuses admission",
      isError (admit snapshot { fixtureRequest with required := [.providerCall] })
        (.capabilityUnavailable .providerCall)⟩,
    ⟨"absent capability refuses admission",
      isError (admit snapshot { fixtureRequest with required := [.database] })
        (.capabilityUnavailable .database)⟩,
    ⟨"same executor and verifier refused",
      unverified.map (fun t =>
        isError (step snapshot t (.verify ⟨7⟩ .accepted))
          .executorVerifierSame) == some true⟩,
    ⟨"cancellation is cancelled, not failed",
      (match admit snapshot fixtureRequest with
       | .ok t =>
         match step snapshot t .cancel with
         | .ok t => t.state == .cancelled && t.outcome == some .cancelled
         | .error _ => false
       | .error _ => false)⟩,
    ⟨"unknown status is distinct and recoverable to queued",
      (match unverified with
       | some t =>
         match step snapshot t .markUnknown with
         | .ok t =>
           t.state == .statusUnknown &&
           t.outcome == some .statusUnknown &&
           (match step snapshot t .requeue with
            | .ok t => t.state == .queued
            | .error _ => false)
         | .error _ => false
       | none => false)⟩,
    ⟨"mathematical obstruction outcome distinct from budget exhaustion",
      (match admit snapshot fixtureRequest with
       | .ok t =>
         match step snapshot t .enqueue with
         | .ok t =>
           match step snapshot t .preflight with
           | .ok t =>
             match step snapshot t (.start ⟨7⟩ ⟨1, 1, 1⟩) with
             | .ok t =>
               match step snapshot t (.finishExecution .obstructed ⟨1, 1, 1⟩) with
               | .ok t => t.outcome == some .mathematicalObstruction
               | .error _ => false
             | .error _ => false
           | .error _ => false
         | .error _ => false
       | .error _ => false)⟩,
    ⟨"external crypto fails closed",
      isError (requestExternal .cryptoHash)
        (.externalUnavailable .cryptoHash)⟩,
    ⟨"external database fails closed",
      isError (requestExternal .database)
        (.externalUnavailable .database)⟩,
    ⟨"bounded queue refuses when full and never evicts",
      (match (⟨1, [⟨1⟩]⟩ : Queue).enqueue ⟨2⟩ with
       | .error .queueFull => true
       | _ => false)⟩,
    ⟨"queue enqueue appends preserving order",
      (match (⟨2, [⟨1⟩]⟩ : Queue).enqueue ⟨2⟩ with
       | .ok q => q.entries == [⟨1⟩, ⟨2⟩]
       | .error _ => false)⟩,
    ⟨"replay is deterministic and reaches completed",
      (match admit snapshot fixtureRequest with
       | .ok t =>
         let events : List Event :=
           [.enqueue, .preflight, .start ⟨7⟩ ⟨1, 1, 10⟩,
            .finishExecution .succeeded ⟨2, 3, 20⟩, .verify ⟨9⟩ .accepted]
         match replay snapshot t events, replay snapshot t events with
         | .ok a, .ok b => a == b && a.state == .completed
         | _, _ => false
       | .error _ => false)⟩,
    ⟨"needs-input round trip requeues",
      (match admit snapshot fixtureRequest with
       | .ok t =>
         match step snapshot t .enqueue with
         | .ok t =>
           match step snapshot t .preflight with
           | .ok t =>
             match step snapshot t (.start ⟨7⟩ ⟨1, 1, 1⟩) with
             | .ok t =>
               match step snapshot t (.finishExecution .needsInput ⟨1, 1, 1⟩) with
               | .ok t =>
                 t.state == .needsInput &&
                 (match step snapshot t .provideInput with
                  | .ok t => t.state == .queued
                  | .error _ => false)
               | .error _ => false
             | .error _ => false
           | .error _ => false
         | .error _ => false
       | .error _ => false)⟩ ]

def main : IO UInt32 := do
  let mut failures := 0
  for check in checks do
    if check.passed then
      IO.println s!"PASS {check.name}"
    else
      IO.println s!"FAIL {check.name}"
      failures := failures + 1
  match happyPath with
  | .ok t =>
    let r := receiptOf t
    IO.println s!"receipt: task={r.taskId.raw} state={repr r.state} \
      outcome={repr r.outcome} verification={repr r.verification} \
      authorityEffect={repr r.authorityEffect}"
  | .error e =>
    IO.println s!"FAIL happy path refused: {repr e}"
    failures := failures + 1
  IO.println s!"{checks.length - failures}/{checks.length} checks passed"
  return if failures == 0 then 0 else 1
