import Aleph.«0.8.1.0.0.FiniteReportIR»
import Lean.Data.Json

/-! Export a versioned packet of finite report certificates. The original
source enumeration is serialized as ordered `[source, value]` pairs. -/

open Lean Aleph.FiniteReport.IR

private structure Replay where
  name : String
  rows : Rows
  certificate : List Nat
  accepted : Bool
  deriving ToJson

private def examples : List Replay :=
  let repeated : Rows := [(4, 30), (1, 80), (4, 30), (7, 10), (9, 80)]
  let relabeled : Rows := [(4, 3), (1, 0), (4, 3), (7, 55), (9, 0)]
  [⟨"empty", [], [], true⟩,
   ⟨"singleton source", [(21, 99), (21, 99)], [0, 0], true⟩,
   ⟨"last-occurrence order", repeated, [0, 2, 0, 1, 2], true⟩,
   ⟨"partition-preserving relabel", relabeled, [0, 2, 0, 1, 2], true⟩,
   ⟨"serialized round trip", normalizedRows repeated, [0, 2, 0, 1, 2], true⟩,
   ⟨"reordered enumeration", repeated.reverse, [1, 0, 2, 1, 2], true⟩,
   ⟨"first occurrence used after reorder", repeated.reverse, [0, 1, 2, 0, 2], false⟩,
   ⟨"wrong class order", repeated, [1, 0, 1, 2, 0], false⟩,
   ⟨"false merge", repeated, [0, 2, 0, 0, 2], false⟩,
   ⟨"false split", repeated, [0, 2, 1, 1, 2], false⟩,
   ⟨"missing label", repeated, [0, 2, 0, 1], false⟩,
   ⟨"inconsistent source", [(4, 30), (4, 80)], [0, 0], false⟩]

private def fixture : IO Unit := do
  for sample in examples do
    unless check sample.rows sample.certificate == sample.accepted do
      throw <| IO.userError s!"finite report replay disagrees on {sample.name}"
  let provenance := Json.mkObj [
    ("sourceRevision", toJson "9e03f5c3cdef0d5191edcbe3ee17a4a6f7f5e20e"),
    ("sourceBlob", toJson "ce7b44d1e804525c3f876a6c86f32c249e65efc0"),
    ("index", toJson "Reasoning.ObserverResolution.fiberIdx"),
    ("checker", toJson "Aleph.FiniteReport.IR.check"),
    ("soundness", toJson "Aleph.FiniteReport.IR.check_sound"),
    ("idempotence", toJson "Aleph.FiniteReport.IR.normalizedRows_idempotent")]
  IO.println ((Json.mkObj [("format", toJson "aleph.finite-report.v1"),
    ("provenance", provenance), ("examples", toJson examples)]).pretty 100)

/-- Replay arbitrary ordered tables through the same checker used by the fixture. -/
private def batch : IO Unit := do
  let source ← (← IO.getStdin).readToEnd
  let tables : List Rows ← IO.ofExcept (Json.parse source >>= fromJson?)
  let accepted := tables.map fun rows =>
    let word := labels rows
    if check rows word then some word else none
  IO.println (toJson accepted).compress

def main (args : List String) : IO Unit :=
  match args with
  | [] => fixture
  | ["--batch"] => batch
  | _ => throw (IO.userError "usage: FiniteReportReplay.lean [--batch]")
