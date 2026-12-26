# Axiom manifest repair — PR #1531, Slice B

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed**, no
merge, no deletions, no status upgrades. Base: `po_aleph_repair/stage`
(7 Lean modules). Toolchain pinned: Lean 4.33.0
(`d8b18978322de05a8f3dba51ef03cf5461676c17`), Lake `5.0.0-src+d8b1897`.

## Manifest: 151, not 138 (delta named)

Declaration verification is by elaborated environment, not regex: a Lean
program importing the 7 modules enumerates theorem constants by module index
(`env.getModuleIdxFor?`), excluding generated/field theorems (parent name is
itself a declaration: `eq_*`, `injEq`, structure fields). Result: 358
declarations in the 7 modules, 263 theorems, **206 user theorems**
(Classifier 63, CoveringHigher 24, Observer 47, MaximalGauge 10,
PlanarRotation 15, CycleQuotient 18, SignedCoordinate 29), zero duplicate
names.

Dedup of prior manifests: Slice C 93 + Slice B 44 + CycleQuotient
`weighted_cycle_zero_edge_collapses_quotient` = **138**, pairwise overlaps 0,
all 138 resolve in the environment. But the final staged sources contain
**13 further PR-introduced theorems** not in that union, so a 138 manifest
would silently omit them (the defect the repair census flagged at 93/137).
Final manifest = **151** = 138 + 13:

- Classifier (3): `joint_coarsest_cost_minimal_of_monotone_cost`,
  `joint_coarsest_not_cost_minimal_countermodel`,
  `joint_coarsest_realized_alphabet_exceeds_report`
  (namespace `Aleph.Discovery.FiberDescent`).
- Observer (10): `static_adequate_iff_kernelLe`,
  `dyn_adequate_iff_kernelLe_comp`, `static_decoder_iff_kernelLe_and_nonempty`,
  `dyn_decoder_iff_kernelLe_comp_and_nonempty`, `dyn_adequate_iff_no_obstruction`,
  `static_kernelLe_not_dyn_kernelLe`, `dyn_kernelLe_not_static_kernelLe`,
  `dyn_kernelLe_of_static_kernelLe_of_fiberLaw`,
  `dyn_kernelLe_of_static_kernelLe_of_report_preserving`,
  `dyn_coarsest_admissible_repair`
  (namespace `Aleph.ObserverDynamicsSeparation`).

Per-module manifest counts: Classifier 63, Observer 47, CoveringHigher 24,
MaximalGaugeEndpoint 5, PlanarRotationGauge 5, CycleQuotient 4,
SignedCoordinateGauge 3. The remaining 55 whole-file theorems are
pre-existing gauge-owner content, out of manifest scope (206 = 151 + 55).

## Verification (fresh build, no symlink reuse)

Dependency oleans were copied dereferenced into a fresh build directory
(0 symlinks; the assembled-closure source tree contained 710 symlinks, 2 of
them broken — `Imported/*.olean`, `ProjectionObstruction/*.olean` — neither
needed by the 7 modules). The 7 staged modules were recompiled fresh in
dependency order with the pinned Lean: **all exit 0**, in-file `#print axioms`
output `sorryAx` count 0. `check_axiom_audit.py` was updated accordingly
(151 `NAMES`, duplicate-name guard, copy-not-symlink, generated
`#check` + `#print axioms` verification file) and run end-to-end: **exit 0**,
151/151 reported, missing [], `sorryAx`/non-standard axioms none (0).
Axiom sets: none 91, propext 23, propext+Quot.sound 16,
propext+Classical.choice+Quot.sound 16, Quot.sound 4, Classical.choice 1.
Whole-file control (all 206 user theorems, `#check` + `#print axioms`):
exit 0, 206/206, `sorryAx` 0, non-standard none. Negative control (bogus
manifest name): exit 1, unknown identifier — the check still bites.

This is assembled-closure evidence only: dependency oleans come from the
local assembled mirror, not the exact PR tree.

## Aggregate `lake build Aleph` — BLOCKED, exact

Fresh tree (assembled `fm/lean` sources, no `.lake` cache, 7 staged modules
overlaid), pinned Lake:

```
cd fm/lean && lake build Aleph   # exit 1, BLOCKED
```

Import coverage recomputed: **435/485** imports of `Aleph.lean` present,
50 modules absent. 845-job graph; 55 failed targets = 50 missing modules +
2 present modules blocked transitively
(`0.2.3.1.5.FutureFaithfulCompression` → missing
`0.8.6.0.0.ProposalFidelityCore`; `0.3.6.0.0.HorizonCertificates` →
`GenesisAtlas.Ch04_HorizonAndEndogenous`, srcDir outside the mirror) +
`GenesisAtlas.Ch04_HorizonAndEndogenous` + job computation + `Aleph`.
55 bad-import errors; every other error line is a no-such-file cascade or
`error: build failed`; **no type errors in any present module**; `sorryAx`
in log: 0. All 7 staged modules **Built** fresh in this run. Assembled
closure ≠ aggregate: `lake build Aleph` exit 0 on the exact PR tree remains
owed and is the merge gate.

## Files

- `check_axiom_audit.py` — 151-name manifest, env-derived, copy-not-symlink.
- `AXIOM_AUDIT_RECEIPT_C.md` / `AXIOM_AUDIT_C_raw.txt` — generated receipt
  and raw `#check`/`#print axioms` output; source sha256 list matches the
  staged files (Classifier `50464aac…`, Observer `7ab8a30b…`,
  CycleQuotient `07d61edf…`, others as in receipt).
- This addendum.
