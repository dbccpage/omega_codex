# Build receipt — Repair A, PR #1531 exact head `a209d5c4`

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed**, no
merge, no deletions, no status upgrades.

## Pins (verified this pass, GitHub connector read)

- PR #1531 `muse/po-to-aleph`, head
  `a209d5c436559c75e4031da2d6f34b3335ea7214`, base `main`
  `3deaf5d7118b78a2363fbbbf427c6af3741238d1`, open, unmerged,
  `mergeable_state: unstable`, 24 changed files, 4734 additions.
  The 24 files are exactly: 8 atlas `paper_claim_ledger.canonical_refs.md`
  snippets, `fm/lean/Aleph.lean` (+3 imports, 482→485), 3 new canonical
  modules (953/490/464 lines), 4 gauge-owner appends, 7 files under
  `Aleph/Discovery/ProjectionObstruction/`, and the 1175-row crosswalk TSV
  (1176 added lines incl. header). No `.github/workflows/**` file is touched.
- Toolchain pin: `leanprover/lean4:v4.33.0`; Lean 4.33.0 commit
  `d8b18978322de05a8f3dba51ef03cf5461676c17`, Lake
  `5.0.0-src+d8b1897`.

## Exact-head aggregate build — BLOCKED (no exact tree locally)

Exact command attempted on the assembled local-mirror tree:

```
cd ~/workspace/po_aleph_repair/work_a/build_tree/fm/lean && ~/.elan/bin/lake build Aleph
```

Assembly: the prior assembled union of local `fm/lean` mirrors
(largest mirror + union-fill; provenance in the earlier slice), re-overlaid
verbatim with the exact-head staged files — the 3 new modules from
`po_aleph_complete/stage` (953/490/464 lines, the head versions; the
`po_aleph/stage` copies at 549/403/304 lines are pre-append and were **not**
used), the 4 gauge owners and the 485-import `Aleph.lean` from
`po_aleph/stage`. Import coverage of the assembled tree, recomputed this
pass: **435/485** imports present; **50 modules absent from every local
mirror** (filename search over the whole workspace found none of the 50
anywhere else), first missing import #66 `Aleph.«0.2.3.1.6.Diagnostics»`,
then the `0.6.4.*` (12), `0.8.1.0.8` (1), `0.0.2.5.*` (9),
`1.1.0.0.199–202` + `1.2.0.0.54` (5), `0.2.4.10–19` (10), `0.8.6.*` (6) and
`Aleph.Woland.*` (5) families. The 435 present modules are stale-mirror
sources, not established identical to head `a209d5c4`.

Result: **exit 1, BLOCKED** (5003-line log, `build_attempt.log` in the work
tree). 845-job graph; 55 failed jobs = the 50 missing modules + 2 present
modules blocked transitively (`0.2.3.1.5.FutureFaithfulCompression` →
missing `0.8.6.0.0.ProposalFidelityCore`; `0.3.6.0.0.HorizonCertificates` →
`GenesisAtlas.Ch04_HorizonAndEndogenous`, whose `srcDir` is outside the
local mirror) + `GenesisAtlas.Ch04_HorizonAndEndogenous` + job computation +
`Aleph` itself. Every `error:` line is a bad-import / no-such-file cascade
(55 bad-import errors; the only other error line is `error: build failed`);
**no type errors in any present module**. The 3 new canonical modules
**Built** fresh in this run (classifier, synthesis, observer); the 4 gauge
owners **Replayed** (cached oleans, sources unchanged since the prior
assembled build — not recompiled this run). `sorryAx` occurrences in log: 0.

This is assembled-closure evidence only. **Assembled closure ≠ aggregate**:
`lake build Aleph` on the exact `a209d5c4` tree remains owed and is the
merge gate, together with the DAG / import-boundary / preservation checks
and address-collision re-verification for `0.2.3.1.8` / `0.4.1.13.11` /
`0.4.2.11.0` on that tree. Nothing in this receipt claims aggregate
verification.

## `pr-fast` diagnosis — pre-existing stale `anomalon` paths, not this PR

Structural diagnosis (run logs not read; the connector exposes no Actions
logs — the failing step is inferred from workflow source + tree contents at
the exact head, and is stated as such):

1. `.github/workflows/pr-fast.yml` at head `a209d5c4` has blob SHA
   `5c58df5dfad51b3badc0d69f820da8c3cc3e8b85`, byte-identical to the local
   base copy fetched earlier for PR #1513, where the same blob was verified
   at that PR's base, head and then-current `main`. PR #1531 changes no
   workflow file and nothing the workflow invokes.
2. The ungated `route` job's **Select lanes** step (line 62) runs, from the
   repository root with no `working-directory`, no `PYTHONPATH` and no
   package install:
   `python -m anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate --base "$BASE_REF" --plan ...`.
   That requires `./anomalon/omega_engine/operations/use_cases/cicd/pr_fast_gate.py`
   or an installed `anomalon` package. At head `a209d5c4` there is no root
   `anomalon/` directory (the only match is the nested
   `dag/derivations/03_finite_obstruction/der_340/evidence/anomalon/`), and
   nothing installs the package. The gate actually lives at
   `omega_engine_operations/use_cases/cicd/pr_fast_gate.py` (present at head,
   blob `766ab90998281943d28d304f06d8210fc745ff99`). The same stale module
   invocation recurs at lines 134 and 162.
3. Second stale path, masked by the route failure: the `fast-gate` job
   (which `needs: route`) references `omega_engine/crates_rs` (lines 98,
   112); `omega_engine/crates_rs/Cargo.toml` does not exist at head
   `a209d5c4` (connector read: path does not exist).
4. PR #1531 does touch `fm/lean`, so the route job's conditional
   import-boundary step (line 58, `fm/lean/Aleph/check_import_boundary.py`)
   is in scope for this PR — but it precedes the Select lanes step, and the
   route job fails at Select lanes regardless of its outcome. Whether the
   import-boundary check itself passes at `a209d5c4` is **not** established
   here (script not present in the local mirrors; owed on the exact tree).

Conclusion: `pr-fast` red on PR #1531 is base-reproducible — stale workflow
paths relative to the tree (gate moved to `omega_engine_operations/`;
`omega_engine/crates_rs` absent at root) — and is not introduced by this PR.
Fixing the workflow is a separate change; it was not attempted here, and CI
was not weakened to manufacture a green result. Prediction to check if logs
become available: `ModuleNotFoundError: No module named 'anomalon'` in the
route job's Select lanes step.

## Owed

1. `cd fm/lean && lake build Aleph` exit 0 on the exact `a209d5c4` tree
   (fetch the 50 missing modules / exact tree first; do not substitute the
   assembled closure).
2. DAG regen + `check_import_boundary.py` + preservation check on that tree.
3. `pr-fast` workflow path repair as its own change (lines 62/98/112/134/162).
