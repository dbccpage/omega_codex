# Slice 3 prerequisite: bounded empty-row RREF completion

The [pre-edit routine](slice3_empty_rref_routine.json) binds the selected clean
math implementation before editing. The existing ExactRowReduction API acts on
canonical BasicMatrix storage and supports PO's BigRational coefficients.
Its public RankRref and RawSubspaceBasis already expose the needed result data.
No new reduction framework or compatibility carrier is needed for this choice.

The current reducer checks completion after a successful pivot. With zero rows
there is never a pivot, so it scans every column; 0 by usize::MAX has zero data
but cannot finish in practical time. Move that existing guard to the column
loop head. Keep all nonempty row arithmetic and refusal order unchanged.

Add a unit regression for both sealed rational types and extreme empty shapes.
A worker/receive deadline bounds failure if the loop regresses; this is a
liveness check for zero-sized work, not a general performance claim. Assert
rank zero, unchanged shape, empty pivots and empty data through the public API.
Retain every other original function body and all existing tests.

The two generic elimination families remain separately dirty and unmodified.
Their zero-area costing issue is not repaired or silently accepted by this
prerequisite. PO-CORE-002 remains open and the PO carrier is not changed here.

On 2026-11-28, all 30 selected canonical rational reduction unit methods passed
locally, including the six-case empty-shape regression, with zero failed or
ignored. The [local verification](empty_rref_local_verification.json) records
the exact tested head, command, raw output hash, current-main integration and
limits. The original publication receipt and pre-edit routine remain frozen.

Jeremy selected local Rust verification as the execution gate and directed us
to ignore exhausted CircleCI free-plan builds. The check reused the existing
shared cache with one job, offline locked Cargo, debug information disabled
and incremental output disabled. The roughly twelve-second command completed
with about 17.6 GiB free. The tested linear-algebra sources and dependency inputs
are unchanged by the current-main integration; the passing result is reused.
No theorem, full workspace build or per-file unit-only coverage is claimed.
