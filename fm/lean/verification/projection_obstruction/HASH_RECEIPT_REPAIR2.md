# Hash receipt — Repair 2, Slice A (PR #1531)

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed**.

Regenerated sha256 hashes of the staged file bytes in this slice, over
the copy of `po_aleph_repair/stage` in `po_aleph_repair2/work_a/work`
(plus the 020/080 snippets, absent from that stage copy and brought in
byte-identical to `po_aleph_complete/stage` before header-only edits;
their pre-edit sha256 values were
`5c16837de0a5cb2da186476b91d7040d1b2de68cc77c72e7cf4829f85a53d587` (020)
and `59e0bc1e73451e75e8c2e7f7e0fda59461f05ad6c1de517475f174644ac1769e`
(080)).

This receipt hashes bytes only. It is **not** a build receipt, not an
axiom receipt, and not evidence that any file compiles or that the
aggregate `lake build Aleph` passes (BLOCKED; see
`BUILD_RECEIPT_REPAIR.md`). A hash is an index, not proof. This file
does not hash itself. If any listed file changes after this receipt is
generated — in particular if a parallel Lean slice's edits are
integrated — the affected hashes must be regenerated in the same commit.

## Slice A files (changed or newly staged, plus the unchanged TSV)

| Path | Lines | sha256 |
|---|---:|---|
| `fm/lean/Aleph/Discovery/ProjectionObstruction/PROMOTION_POLICY.md` | 134 | `76d2b358bcd71f52aa761d06fc330055449f75c393f38fe3732db3c4ded6d406` |
| `fm/lean/Aleph/Discovery/ProjectionObstruction/check_crosswalk_reconciliation.py` | 369 | `660c5dbc56f6b21c334d8e5f6865a282befd98cf554e76b946c10fc88560d8fb` |
| `fm/lean/Aleph/Discovery/ProjectionObstruction/CROSSWALK_RECONCILIATION_REPAIR.md` | 187 | `17d380d60e80a9ea04b4477f63427ff69326436221240d73965e44ba89a8adba` |
| `atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity/paper_claim_ledger.canonical_refs.md` | 53 | `8958e4a3d43fba2136c02f2a8fb7c014b4cee393d2ce68d3cb7d7e3939089740` |
| `atlas/papers/003_projection_obstruction/030_m_compatible_gauge_classification/paper_claim_ledger.canonical_refs.md` | 71 | `c9552e617cd68b5a78ceaf0a362b1902c5a91c86e6890332f8a1be3dad93872e` |
| `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification/paper_claim_ledger.canonical_refs.md` | 101 | `51407eb3e13acd7c0f347405163f2c710777d40e435b51fe26e6511991319c91` |
| `atlas/papers/003_projection_obstruction/050_vector_and_quantum_observer_geometries/paper_claim_ledger.canonical_refs.md` | 106 | `0089e7bca98cb102e9d65d1bca008e9ac635b04fe1b568a0a2f56865ade40e43` |
| `atlas/papers/003_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/paper_claim_ledger.canonical_refs.md` | 106 | `1a7d379e6bdb0a87ca89424bee3b7b2f0fa427851ec1fe6d029816f404d9d24f` |
| `atlas/papers/003_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/paper_claim_ledger.canonical_refs.md` | 47 | `fb34cbd27758125307d69bd774098cd2b7d827c6bf48cc7ac36e08f5ca043bb2` |
| `atlas/papers/003_projection_obstruction/080_certified_adaptive_quantum_dynamics/paper_claim_ledger.canonical_refs.md` | 31 | `700cfd7a9ed8b255d44d536962620baccbad6b41510772747ce5f0908e624f59` |
| `atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/paper_claim_ledger.canonical_refs.md` | 90 | `8a295869f69075c88b1732dcb41fbe8dc168c4bc06098c4f1dff335edd8faf78` |
| `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv` | 1176 | `b6865caf5b66762ce4b088cdfd0213a6bba50686df0bc0efaed3c2aedf324d83` |

The TSV is listed to pin that Repair 2 changed no crosswalk row: its
hash is the hash of the base stage copy.

## Lean modules present in the stage copy (observed, not edited by Slice A)

| Path | Lines | sha256 |
|---|---:|---|
| `fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean` | 1086 | `50464aac5c9d386f410f8d0e5ef51c9e0d2be7fa7d22efa8c7685b0b58fcb844` |
| `fm/lean/Aleph/0.4.1.11.0.MaximalGaugeEndpoint.lean` | 208 | `da5523599f11aaac533f5eebb3406d9a6fb251b1b875c4ba3af6c0c700bd7ba1` |
| `fm/lean/Aleph/0.4.1.12.1.PlanarRotationGauge.lean` | 195 | `c5697a63738c187f58221802b4157fc0794b6e1b8affb9e559697cf1364a8875` |
| `fm/lean/Aleph/0.4.1.12.2.CycleQuotient.lean` | 301 | `07d61edfd56256c5fcd960018830dd93b4e59926c57ce3772ab724de7b527b51` |
| `fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean` | 490 | `b6966aa36122da1f4994898f0e060f53ffd0e537d9504d94629bf251bb1e51f4` |
| `fm/lean/Aleph/0.4.1.6.0.SignedCoordinateGauge.lean` | 435 | `27854faa01453a7f91ea772e018929b6fb6d253e2e6829f97a8a5e014a9ade9c` |
| `fm/lean/Aleph/0.4.2.11.0.ObserverDynamicsSeparation.lean` | 638 | `7ab8a30bbbcdde5f89db602bd0555f9937a7b409951fc343db17d525f01ebd4e` |

These supersede the stale line/hash prefixes for
`FiberDescentClassifier`, `ObserverDynamicsSeparation`, and
`CycleQuotient` in `REPAIR_CENSUS_1531.md` §0 (which audited earlier
sources: 953/464/277 lines). Slice A did not edit, compile, or
re-census these modules; declaration counts from that census do not
automatically carry to these bytes, and the axiom-audit manifest/receipt
must be regenerated against the final integrated sources.

## Non-repo draft

`PR_DESCRIPTION_REPAIR2.md` (staged beside the work tree for the parent
to apply as the PR description; not a repo file): 108
lines, sha256 `76b4541707531f4e68c9d810f890a442a019e20c727b20e1b04756db88a7df93` at generation. The parent updates it at push
time, which will stale this hash by design.
