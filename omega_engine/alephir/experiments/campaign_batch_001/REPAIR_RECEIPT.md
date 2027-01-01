# Batch 001 repair

AuthorityEffect: None.

`RECEIPT.md`, `batch_001_receipt.json` and `batch_001_manifest.json` are the
first run, left unchanged. This file replaces the conclusions of `RECEIPT.md`.

## Result

`batch_001_repair_receipt.json` binds the run to the git revision, source
hashes, toolchain, executable hashes, candidate ids and outcomes.

| Status | Value |
|---|---|
| Build | partial: 100 of 102 modules |
| `FrontierHappyMincut` | `OVER_2GB` (the kernel's OOM-kill count rose by 1) |
| `AdsHappyEntropyMincutTarget` | `BLOCKED_DEPENDENCY` (imports the above) |
| Export | ran: 15,644 declarations, 1,146 candidate clusters |
| Replay | ran: 206 candidate pairs from the top 50 clusters |
| Verification | complete: 206 of 206 reached Lean |
| `kernel-definitional` | 37 pairs |
| `exact-structural` | 7 pairs |
| `unresolved` | 162 pairs: the `rfl` check failed |

The 44 confirmed pairs cover 78 declaration names in 34 groups. Nothing was
removed or rewired. `unresolved` does not mean the two differ: only `rfl` was
tried. The other 1,096 clusters were not sent to Lean.

A second run gave the same module statuses and the same class for every pair
(candidate ids differ between runs because each carries a fresh nonce).

## Corrections to the first receipt

- `AdsHappyEntropyMincutTarget` was never shown to need more than 2 GB.
- The replay crash needed no owner decision: the validator was ASCII-only.
- The 2 GB cap was a cgroup made by hand. The runner now sets it, reads it back
  and refuses to run without it.

## Limits

- The engine holds about 1 GB while its verifier runs, and together they pass
  the cap. The runner then replays the engine's candidates on their own. The
  engine's request binding is not applied to those rows.
- `Aleph.Core.«7.0.GenesisGroundAndFibers»` differs from its inventory hash.
  Batch 001 took it; `select_batch.py` now rejects such a seed. Ten inventoried
  files differ and one is missing.
- `select_batch.py` now reads `campaign_progress.json` and will not repeat
  batch 001's seeds. Batch 002 was not selected or run.

## Reproduce

```
cargo build --release --locked --manifest-path src/alephir/Cargo.toml --bin aleph-ir
(cd fm/lean && lake build aleph-export-ir aleph-demand-check aleph-blind-replay)
python3 omega_engine/alephir/experiments/campaign_batch_001/build_batch.py 001
```

Evidence is in `repair/`: `audit.json.gz`, `candidates.json.gz`, `rows.json.gz`.

## Applied (after the run above)

Asked for on 2027-01-01, after the repair. The receipt and evidence above
describe the sources before these edits, so `select_batch.py --check 001` now
also reports the edited files.

Five repeated proofs are now references to one original, with names unchanged:

- `Genesis.Ch03.fin_pigeonhole` to `Capacity.fin_pigeonhole`; its private
  helpers went with it.
- `SnPresentation.old_image_base'` to `old_image_base`.
- `CarrierBoundary.irrefl_witness_ne`, `no_witness_on_subsingleton` and
  `swapInvariant_classifier_cannot_separate` to `CarrierCut` (one new import).

The 43 affected modules have the same build result before and after (42 built;
`TaskBoundReplay` fails both times), the edited declarations have the same types
and axioms, and the import boundary report is unchanged.

Left in place:

- `ReportCapacity` and `ConstructiveSynthesis` copies of `fin_pigeonhole`: they
  use fewer axioms than the original, so a reference would add some.
- `foldr_scale`: DAG receipts pin its file hash.
- One-line proofs, existing references, generated `contract.*` files, structure
  fields and distinct short names: no proof text to save.
