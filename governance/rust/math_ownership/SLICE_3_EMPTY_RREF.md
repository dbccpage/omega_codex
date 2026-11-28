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

Hosted native verification is pending because CircleCI reports exhausted
free-plan credits. No local build resumes. Source parsing or metadata checks
do not establish a native pass, theorem or per-file unit-only coverage result.
