# Slice 3: canonical rational normalization at Core boundaries

The [pre-edit routines](slice3_core_rational_routines.jsonl) bind three open
findings and their exact source bytes before any edit. The [backend
inspection](core_rational_pre_edit.json)
records locked num-rational 0.4.2 constructor, reduction and into_raw behavior.
Both Core crates already depend on it; this batch adds no dependency.

Retire the evidence DTO's private BigInt GCD. Keep the zero-denominator None
before calling the actual BigRational constructor, then take its normalized
parts into the unchanged numerator/denominator fields. Keep wire shape and
arbitrary precision. The canonical number-theory Rational is this same type;
using its real upstream name avoids a reverse Core-to-number-theory cycle.

Retire the canonical-price-text validator's private BigUint Euclidean loop.
Normalize a temporary rational and compare its parts with the supplied parsed
parts. Keep byte grammar, text cap, positive fraction guards and refusal of
unreduced text. The operation validates supplied spelling rather than changing
it. Retire the second GCD in Price::exact by calling the existing canonical-text
validator only at the same final match guard. Keep typed error precedence.

Add six unit methods for signed/zero/huge normalized evidence, wire round-trip,
canonical and unreduced text, byte limits, error variants and the difference
between exact results and supplied input prices. Retain the seven evidence and
three exact-domain units. Leave float-shaped denominator policy, all other
original function bodies, historical receipts and authority effects unchanged.

Reinspect the three files, refresh source-bound decisions and verify all raw Git
inputs. Findings remain open until the selected local unit methods pass. No
full workspace build, Lean check, theorem or unit-only coverage is claimed.

Current focused local verification

Local verification at e57449431c54c36136f29a7f95f0facfb76468cb: 16 unit and 0
integration methods passed, zero failed or ignored. The actual --lib/--test
commands and reversible raw logs are recorded in
core_rational_local_verification.json. Per-file unit-only coverage remains
unmeasured.

The [local integration record](core_rational_local_verification.json) binds the
current ownership artifacts and verifies the original receipt at its own
historical revision. Original plans and published evidence remain frozen. The
user authorizes local Rust tests and review as the merge gate, ignoring CircleCI
credit failures and app goal status.
