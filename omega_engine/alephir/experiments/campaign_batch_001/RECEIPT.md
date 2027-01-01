# AlephIR campaign, batch 001

AuthorityEffect: None.

Stage 1 ("one real batch") of the campaign prompt in
`/mnt/project-files/alephir-campaign/alephir-campaign-prompt.md`. First real run;
no earlier trial's files exist in the repo. Built and audited here, on one
4-core / 15 GB sandbox; no paid calls, no network needed after the Lean
toolchain and Rust crates were fetched once.

## Files taken, built, failed

- Selection: `select_batch.py` re-derives `ready_files.py`'s READY-by-import-name
  prediction from `fm/lean/_lean_tree`, across all own collections (Aleph,
  AlephIR, Derivations, NormalForms, OmegaEngine, ProofChecks, Verifications),
  then takes the 75 lexicographically-first READY **Aleph** files and closes
  them under their READY dependencies.
- One inventoried file (`Aleph.AlephExplanations.FoundationalCorrespondences`)
  predicted READY does not exist on disk (only `.md` twins remain); it was
  dropped before building, not counted as built or failed. Stale inventory,
  exactly the risk the campaign prompt calls out.
- **75 seed files + 27 dependency files = 102 files taken.**
- Built as an isolated Lake project (`/tmp/aleph_campaign_batch_001`, outside
  git) with Lean 4.35.0, under a 2 GB memory cap.
- **100 of 102 built.** `FrontierHappyMincut` and `AdsHappyEntropyMincutTarget`
  were OOM-killed (cgroup peak hit exactly 2,147,483,648 B = 2 GiB) and were
  parked as `OVER_2GB` per the campaign's rule 2; the other 100 then built
  clean. Each park cost one retried `lake build` (3 attempts total).
- This sandbox has no systemd (`systemd-run` fails: "System has not been
  booted with systemd"), so the cap was enforced with a cgroup v1
  `memory.limit_in_bytes` group instead, with `lake build` pinned to one CPU
  (`taskset -c 0`) so its own scheduler runs one `lean` process at a time —
  plain parallel `lake build` let several lean processes add up past 2 GB
  even though no single file needed that much.

## Theorems and candidate duplicates

- 2,607 theorems/lemmas by source-text scan of the 102 taken files (declarations.py
  regex scan, not yet Lean's own count).
- `aleph-ir audit` on the 100 built files: **15,644 declarations**, **1,146**
  exact-type-key clusters (candidate duplicates/equivalents), of which the
  first 200 are listed in `audit.json` (cluster listing cap). `trim` refused a
  scoped rebuild because 2 modules have no built `.olean` (the two parked
  files) — expected, not a new finding.

## Verified relationships: blocked, not zero

**`replay_status` came back `unavailable`, not a verdict.** The Lean replay
verifier (`verify_replay.py`) crashed on the very first declaration pair with:

```
ValueError: unsafe right name: 'DRE.BoolTerms.zero₂'
```

`infrastructure/verify_names.py`'s `validate_name` rejects any name containing
a Unicode subscript digit (`₂`), which is ordinary notation in this corpus
(e.g. `DRE.BoolTerms.zero₂`). That aborts `verify_pairs` for the *whole* batch
instead of skipping or reporting the one pair, so **none of the 1,146
candidate clusters were actually checked by Lean this run.** This is a real
bug in AlephIR's own replay path, not a corpus problem — filed below as the
batch's one sprint task (`NEEDS_OWNER`, since AGENTS.md forbids deleting
files and this needs a decision on how `validate_name` should treat
subscripted identifiers). No duplicate was promoted or removed because no
duplicate was checked; this is not evidence that there are none.

## Machine time and memory

| Step | Seconds | cgroup peak |
|---|---|---|
| `cargo build --release` (aleph-ir) | ~79 | not capped |
| `lake build` (aleph-export-ir/aleph-demand-check/aleph-blind-replay, whole fm/lean project) | not separately timed | not capped |
| Batch 001 `lake build` (3 attempts, 102→100 files) | ~110-175 per attempt | 2.00 GiB / 0.23 GiB / 0.20 GiB |
| `aleph-ir audit --verify-top 50 --jobs 1` | 174.2 | 2.00 GiB (hit the cap again; see below) |

The audit step's cgroup peak also read exactly 2 GiB, but `aleph-ir audit`
itself exited 0 with a valid `audit.json`; the crash above is inside the
*verifier* subprocess (`verify_replay.py`, spawned by `aleph-ir`), so the
cgroup peak is shared across parent and child and the crash, not a second
OOM, is what stopped verification.

## Applied this sprint

Nothing. Stage 1 is build, export, audit and record; Stage 2 ("every finding
gets applied") is explicitly out of scope for this run, per the coordinator's
instruction to stop after the first batch and report.

## Training records, test sets

None produced or sealed this run (out of scope; the campaign's own `dataset`
CLI step does not exist in the built `aleph-ir` binary yet — `acquire`,
`audit`, `ingest` exist, `dataset` does not).

## Tasks waiting on the owner

1. **`NEEDS_OWNER`**: `verify_names.validate_name` refuses identifiers with
   Unicode subscript digits (`₂`, `₁`, ...), which this corpus uses. Decide
   whether to allow them (they are valid Lean identifier characters) or
   require ASCII-only canonical names before replay, then fix
   `omega_engine/alephir/aleph_ir/infrastructure/verify_names.py`.
2. **`OVER_2GB`**: `FrontierHappyMincut` and `AdsHappyEntropyMincutTarget`
   need more than 2 GB to build alone. Not investigated further (out of
   scope for batch 001); a future batch can profile peak memory per file.
3. **Stale inventory**: `Aleph.AlephExplanations.FoundationalCorrespondences`
   is in `fm/lean/_lean_tree` but missing from disk (only `.md` copies
   remain). The `_lean_tree` inventory should be rebuilt before batch 002.

## Number of surprises

One: the name-validator crash above, which blocked all verification this
batch. Not yet classified as a pattern, idea, or shorter statement per
section 12 — it is an AlephIR bug, reported above instead.

## Next batch

Batch 002 should: rebuild `_lean_tree` to drop stale entries, pick the next
75 READY Aleph files after this batch's seeds, and fix the subscript-name
bug first so replay can actually verify clusters — otherwise every batch
will report the same `unavailable` non-result.
