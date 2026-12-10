# Woland v005 genome store

Run `woland_v005` with a UTF-8 JSON envelope containing `cmd` and `body`. The command is `genome`. Each invocation reads and updates the local event file in its working directory. The replay uses a fresh temporary directory. A file lock serializes writers and an atomic rename publishes each validated change.

| Operation | Exact body fields | Stored result |
| --- | --- | --- |
| record | op, text | The original nonempty Unicode string and its genome id |
| edge | op, from, to | Two different existing ids and an incremented causal-edge count |
| precedent | op, genome_id, citation, weight | One existing id and a citation at integer weight `{"numerator":0,"denominator":1}` |

The genome SHA-256 input is the ASCII prefix `woland-v005-genome\n`, the original UTF-8 text, and one LF byte. Prefix the lowercase digest with `op_`. Unicode normalization and whitespace trimming would change this contract. Repeating the same text reuses its id. Refusals return exit 1 with an error and a null row. The event file contains the accepted operation bodies. Replaying those events reconstructs the count.

The [product plan](../../../../anomalon/omega_engine/woland_v005/runs/NEXT-W-1/PRODUCT_PLAN.md) links the v001 design, the signed roadmap, and the source review. Each runner observation also binds its exact compact UTF-8 stdin with SHA-256. Its reply id hashes `woland-connect-reply\n`, sorted-key compact UTF-8 JSON for the complete reply, and one LF. The source digest covers repository-relative Cargo.toml, Cargo.lock, then lexically sorted src/**/*.rs paths. Each path is followed by NUL, LF-normalized file bytes, and NUL. A bare CR is refused.

**Supports** storing, reopening, and replaying the two genome fixture inputs, one distinct-id edge, and zero-weight precedents.

**Does not support** curvature measurement, ancestry ranking, or automatic promotion.

**Narrowest defensible claim** the tested self-edge and invalid weights leave the measured causal-edge count unchanged.

**Next test** record a real pinned Lean exit for a good and a bad snippet in v006.
