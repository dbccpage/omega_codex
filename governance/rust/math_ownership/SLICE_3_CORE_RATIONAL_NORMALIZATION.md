# Slice 3: canonical rational normalization at Core boundaries

The [pre-edit routines](slice3_core_rational_routines.jsonl) bind three open
findings and their exact source bytes before any edit. The [backend inspection](core_rational_pre_edit.json)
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
