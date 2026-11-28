# PR #604 review repairs

The supplied review covers head
efb2a7c2280e9a456fc439a364cd943d66844bd6. Its regression fixtures were inspected
before execution and adapted into the scoped test directory without changing
their expected routes. The original review archive remains unchanged.

## Findings and checks

- Module routing now distinguishes ordinary file modules, explicit path
  attributes, inline path overrides, and literal includes. Traversal visits
  distinct source/directory pairs and uses separate ancestry checks to bound
  recursive routes. See the [Rust module rules][modules] and
  [include documentation][include].
- Pending outer attributes survive line, block, and documentation comments
  until the following item consumes them.
- Identity allocation reserves retained IDs before allocating new IDs.
  Reusing a moved file's old path receives a deterministic unused UUID while
  the moved file retains its identity.
- The CLI rejects a different checkout supplied through root selection before
  enumeration. Run the scanner located in the checkout being scanned.
- Collection detects edits to its input ledger, and publication checks that
  ledger again immediately before replacement. These checks do not establish
  a general cross-process locking protocol.

Before repair, all seven graph counterexamples and the identity refresh
counterexample failed on the reviewed head. Each graph fixture compiled as
a standalone Rust library before its graph assertions failed. This reproduced
the supplied review without relying on graph-internal consistency.

After repair, the complete scoped suite passes **24 test methods**, including
all seven compiler-backed graph cases, move/reuse refresh and repeated refresh,
allocation with multiple retained-ID collisions, distinct module contexts,
bounded recursive routes, root selection, and concurrent ledger edits.

The compiler used here is rustc 1.99.0 (b940084d7 2026-09-28). The review archive
records its own earlier run using a different compiler. No full Rust workspace
or Lean build is claimed.

The [repair receipt](review_repair.json) records the supplied archive's digest,
test commands, regenerated artifact hashes, and the full regeneration result.

## Scope

The census still includes every one of the same 4,711 Rust paths, with the
same source bytes and file IDs. Its mathematical classification, dirty flags,
findings, reviews, and coverage remain in their unreviewed Slice 1 state.

The source graph no longer substitutes the filename-stem metric_return file
for the missing module beside gravity/regge_walk.rs in its explicit-path
context. The missing route is recorded for later source inspection.
This repair changes the census and its tests, not the pre-existing Rust layout.

[modules]: https://doc.rust-lang.org/reference/items/modules.html
[include]: https://doc.rust-lang.org/std/macro.include.html
