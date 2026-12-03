# Rust ownership reconciliation for Slice 5

**1,516 of the 1,519 historical findings remain open** at both reviewed revisions. Of those, 1,490 retain their reviewed source bytes and 26 were revalidated on edited source. Three have tested successors. Every historical finding has a disposition. A repository-wide finding count still needs an ownership inspection of new files and newly introduced code. [Pinned checkpoints](checkpoints.json)

## Which files moved

The cohort comes from the published ownership ledger at the checklist edition. Its 4,728 reviewed digests match the Rust source at `7476249951e35f05f5bc57f286dc2e1bf52335ae`. That commit's own copy of the ledger describes an earlier inspection. The replay reads the source and the published decisions at their respective revisions. [Published progress](https://github.com/dbccpage/omega_codex/blob/04fe9b49989234943217f66f6bce4161f8a283e0/governance/rust/math_ownership/review_progress.json)

| Comparison | Checklist `04fe9b499892` | Later main `365a377bea69` |
| --- | ---: | ---: |
| Tracked Rust paths under `code/rust` | 4,802 | 4,806 |
| Same path and blob | 3,679 | 3,679 |
| Same path with edited bytes | 90 | 90 |
| Historical paths absent | 959 | 959 |
| Current paths without a same-path census entry | 1,033 | 1,037 |
| Historical IDs at verified move destinations | 960 | 960 |
| Current files outside the historical cohort | 74 | 78 |

At the checklist revision, the 1,033 new path names comprise 960 move destinations and 73 additional files. One additional file occupies a reused historical name. The signed-tensor kernel moved with its six open findings into information theory. Its old name now holds a forwarding module. This accounts for the 960th move and the 74th file outside the cohort. The later revision adds four sources in the standalone `mub_n6_cover` crate. [Moved kernel](../../../../code/rust/math/information_theory/signed_tensor_crossing.rs) · [Forwarding module](../../../../code/rust/spine/signed_tensor_crossing.rs)

Of the 960 moves, 953 retain their historical bytes and seven have edits. At their original paths, 3,679 files retain their bytes and 89 have edits. For each registered move the replay checks the removal and addition in the move commit and its parent. It checks the Cargo package name when moving a crate. This preserves four separate IDs for identical build scripts in algebraic fields, finite probability, holonomy and homology. A blob match by itself leaves an unregistered destination unconfirmed. [Seven-crate move](https://github.com/dbccpage/omega_codex/commit/50695f2cdd311303c80e24ff7de787dd97e2fde1) · [Second move and directory register](https://github.com/dbccpage/omega_codex/blob/6220b970b23aea42dbfe83d768084a74b8aed073/code/rust/math/directory_moves.tsv)

## What changed in the findings

The 29 historical findings on edited source span 24 files. Each of the 26 open decisions has a current path, digest, symbol, LF line range and reason. Three of those decisions have a second source binding for the later revision. For example, the WDP chapter delegates real rational square roots while still constructing and checking a Gaussian rational root locally. The MUB box-cover wrapper calls a bounded helper in the same file, which still splits the boxes. [Reviewed decisions](reviews.jsonl)

| Resolved historical finding | Tested successor and covered behavior |
| --- | --- |
| Stinespring rational dot product | The physics fixture calls the exact-field matrix provider. Five caller tests and one provider test cover signed inputs, cancellation, Gram entries, shape and refusals. The existing receipt binds both sources at its tested revision. [Stinespring receipt](../stinespring_dot_successor.json) |
| MUB multiset next permutation | The physics entry points re-export the MUB charge-word generator, which calls the combinatorics iterator. An independent mask enumeration checks both ordered 20-word sequences. Two native caller tests exercise both exports. [Source bindings and test names](successors.json) |
| WDP rational linear algebra | Four WDP operations delegate to the exact-field providers. Two caller tests check exact RREF, pivot and free-column ordering, rank, a signed rational product and empty shapes. The historical interface assumes rectangular matrices with compatible dimensions. [Source bindings and test names](successors.json) |

The MUB and WDP focused tests ran at the later revision. The listed caller and provider bytes match both revisions. The repository contract policy ran in its default warning mode. It reported a missing companion record at the current MUB physics caller path. The named library tests passed. Missing or competing successor evidence produces a pending disposition. Both checkpoints have zero pending findings and zero newly justified exceptions.

## Replay and inspect the records

Use a checkout containing the recorded Git history, Cargo and Python 3.12 with the pinned census dependencies. From the repository root, the following commands reproduce the published reports. Each checkpoint includes the row count and SHA-256 of both JSONL streams. [Python requirements](../requirements.txt)

```sh
tool=governance.rust.math_ownership.reconciliation.reconcile
edition=04fe9b49989234943217f66f6bce4161f8a283e0
later=365a377bea69e144fc0ebacd21646d61a21b590b
reports=$(mktemp -d)
python -m "$tool" --target "$edition" --check
python -m "$tool" --target "$later" --check --report files > "$reports/files.jsonl"
python -m "$tool" --target "$later" --check --report findings > "$reports/findings.jsonl"
jq -r 'select(.relation == "outside_historical_cohort") | .current_path' "$reports/files.jsonl"
jq 'select(.status == "resolved_by_receipt")' "$reports/findings.jsonl"
python -m unittest governance.rust.math_ownership.reconciliation.test_reconcile
```

The file stream joins historical and current paths by file ID and includes current Cargo routes. Files outside the cohort have a null historical ID. The finding stream has one row per historical open ID. To compare a subsequent committed tree, supply its revision and omit `--check`. A new edit needs a matching source review or a verified receipt to update a finding on that file.

Cargo metadata runs offline and locked against temporary copies of the target's tracked source and manifests. At the later revision the main workspace has 94 packages and 1,332 targets. Thirteen additional workspaces contain 14 in-scope packages and 33 targets. The report distinguishes declared target roots from syntactic module and include routes. It records 58 paths with no discovered route and 133 static-reference issues at both revisions. Macro expansion and feature-specific compilation remain outside this route census.
