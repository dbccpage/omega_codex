# wdp consolidation checkpoints

AuthorityEffect: None. Nothing pushed; parent pushes PR. Pinned mirror commit 5e0eb8dc.

## Slice group 1 (inventory, duplicates, baseline) — done
- INVENTORY.md: 422 files, 121,289 lines, 902 #[test], engine_wdp single crate, PolyForm-Noncommercial-1.0.0 sole license. PR #1133 MERGED 2026-12-09; DDC home settled.
- Headline: orphan mod.rs tree 73 files/10,159 lines unreachable from lib.rs and all Cargo targets; lib shadows cochains/obstruction via #[path].
- DUPLICATES.md: derivation-controls scaffold largest reachable duplication; DDC 4 letter lists/3 dialects, tape_rules zero consumers; ≥5 divergent canonicalizers; Cochain namesakes rename-not-merge; no body duplicates >20 lines outside derivation-controls.
- BASELINE.md: full crate build impossible in mirror (24 sibling paths absent, registry cache incomplete, no lockfile). Standalone baseline green: 152 files, 284 tests (tape_rules 8/8; derivation_controls 151 files/276 tests file-by-file).

## Slice group 2 — done, staged (13 files under stage/code/rust/wdp/)
- A: DDC single letter-list owner DdcOp::ALPHABET/LETTERS; parser legacy L→Λ explicit alias; agent_contract Lambda wire dialect derived; tape_rules fenced std-only mirror pinned by census test. Harness 30/30, tape_rules standalone 8/8 before/after, accept-set equivalence 0 diffs/22 probes.
- B: types::rational_text single owner (observation_cost reducing wrapper preserved — copies were NOT all identical); canonical_triple owner; coda/q test fixtures shared; orphan banner on mod.rs; DELETION_LIST.md (73 files + 6 retired bodies).
- C: scaffold_census.py pin (ControlReceipt 47/1 body; Rat ×7 divergent disciplines correcting DUPLICATES.md; Frac unchecked defect pinned); 6 mutations rejected; SCAFFOLD_PLAN.md recommends pin-not-merge.
- Shared-file note: ddc/parser.rs carries A+B hunks merged, harness-verified as merged.
- Fence: full engine_wdp build unverified (missing siblings); standalone/harness receipts only.

## Decision gates for Jeremy
- Orphan tree keep-as-reference vs delete (73 files).
- Full-crate baseline route: sparse clone/tarball of code/rust + cargo fetch/vendor vs continued standalone-only verification.
- Canonicalizer merge only behind byte-pinned golden tests.
- Frac unchecked i64 arithmetic defect in derivation controls.
