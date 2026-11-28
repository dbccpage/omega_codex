# Slice 3: canonical standard-form LP pairings

The [pre-edit routine](slice3_standard_lp_dot_routine.jsonl) binds the source
before editing. Focused inspection found a generic zipped rational dot kernel
in a previously clean audit row. The max-form batch records the same new
finding but leaves it open; this independent batch remediates only that
primitive, with no dependence on the new max-form API.

Replace the three helper calls and inline transpose-column sum with direct
canonical exact matrix::dot calls. Keep the constructor, private shapes,
positive-denominator and negative-primal checks, unrestricted dual signs,
ordered row/column/objective checks and boolean refusal surface. Existing
shape invariants make provider length errors unreachable; such errors map to
false. A cloned column vector only adapts storage. Retire the private helper
and add no public facade or dependency.

Add four focused unit methods: literal fractional and 200-bit values, shape
and malformed-scalar refusals, violated constraints/objectives with valid
negative dual cases, and explicit zero dimensions. Retain all three original
solver unit methods and every other original function body, including simplex
search and pivot-budget behavior. CI selects seven solver methods and one
canonical dot method. The finding stays open until those methods actually run.

The [receipt](slice3_standard_lp_dot_receipt.json) records source, artifact and
execution bindings. Regenerate/check discovery and complete ownership, verify
raw Git inputs, and keep all original verified receipts frozen. No local
native build resumes; per-file 85 percent unit-only coverage remains outstanding.
