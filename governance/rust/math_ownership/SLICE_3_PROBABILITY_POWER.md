# Slice 3: canonical rational powers for probability moments

The probability simplex module had a private repeated-squaring kernel. It now
uses the real canonical Rational constructor and the unsigned `num_traits::Pow`
implementation supplied by its existing locked dependencies. No scalar backend,
export, wrapper or dependency is added. The number-theory generic power API keeps
its existing exponent budget.

The [pre-edit routine](slice3_probability_power_routine.json) binds the original
source, all actual helper consumers and the dependency members inspected before
implementation. The [publication receipt](slice3_probability_power_receipt.json)
records the source checks and unrun publication state. It remains frozen. The
[local verification](probability_power_local_verification.json) records all 22
selected simplex unit methods passing on the integrated source and closes the
finding. The
inspected external source members match the cached crate archives, whose SHA-256
checksums match Cargo.lock; no dependency source is copied into this repository.

A direct call to the generic number-theory power function would narrow the
probability API: its bound is 2^20, while power_sum accepts every u32 exponent.
An inherent rational power call also has a signed i32 exponent. The explicit
unsigned trait preserves the real full-range contract.

Probability constructors can retain accepted positive unreduced raw fractions.
The library trait powers numerator and denominator separately, so each mass is
first reduced with the existing canonical Rational::new constructor. This avoids
powering a raw unit mass such as 2/2 into huge intermediate integers. Zero masses
are still filtered before power, so exponent zero still counts only support.
Input validation and every other probability operation remain unchanged.

Of 49 original function bodies, 46 are byte-identical. One private kernel is
retired, power_sum changes and one bounded test oracle is migrated directly to
the real trait. Three new unit methods cover full-u32 small-output cases, exact
200-bit-denominator moments and accepted raw fractions. Extreme exponents are
used only with canonical zero/unit bases or a Dirac state; arbitrary huge powers
have no new memory or work guarantee. The repeated-multiplication oracle remains
bounded to twelve small test cases and has no production route.

The source token scan covers all 4,718 authored Rust paths. It finds the old
helper definition, one production call and one use inside an assertion macro.
This is syntactic evidence; macro expansion and constructed identifiers are not
proved absent. Historical inventories remain unchanged.

CI retains all 15 previous Rust commands and selects all 22 simplex unit methods.
They are UNRUN at publication. Rust/YAML parsing and full offline locked metadata
pass with 369 packages / 92 workspace members. Cargo files and both scalar provider
files are byte-identical to main. Parsing and resolution do not establish native
compilation or test success.

The audit is regenerated at the committed source revision. All five census
artifacts and raw Git inputs are checked; the receipt binds the publication tree.
Only the selected review and one real scalar catalog entry change. The file stays
pure_math and is clean for this finding after local verification. Other PRs are
separate
source snapshots; this batch does not reseal their receipts.

Jeremy's 2026-11-28 instruction selects local Rust verification and directs us
to ignore exhausted CircleCI free-plan builds. On the integrated source, all 22
selected unit methods passed locally with zero failed or ignored, using offline
locked Cargo, one job, the shared cache, debug=0 and incremental output disabled.
Per-file 85% unit-only executable-line coverage remains unmeasured; no full
workspace, mathematical theorem or authority result is claimed.
