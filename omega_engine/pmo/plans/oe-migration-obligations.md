# OE Migration — Outstanding Wiring Obligations

**AuthorityEffect:** `None`.
**Date:** 2027-01-01 (America/New_York).
**Pinned to:** `main` at `63bf4c312ac4ecd2c93c265f04f9c1abd212234a` (PR #2023 squash merge), the base of branch `arlo/oe-big-move-followup`.
**Context:** PR #2023 (OE big move) and its follow-up resolved the folder decomposition and the collision leftovers. The items below are integration debt that remains after those moves. They are recorded obligations, not completed work.

1. **Operads crates not yet connected to the v0 runtime.** `omega_operads` and `pfp_operads` were relocated to `src/omega_engine_v0_runtime/crates/` and registered as members of the `src/` workspace, but the v0 runtime crate itself (`src/omega_engine_v0_runtime/Cargo.toml`) still depends only on `_v0` (`../omega_engine_v0`). No runtime code path consumes the relocated crates yet.

2. **`omega_types` extraction from `crates_rs` still owed (Wave 0 item, PR #2019 re-census).** `omega_operad_canon` (runtime workspace) still path-depends back into `omega_engine/crates_rs/omega_types`, and `omega_operads` now does the same at the corrected depth (`../../../../omega_engine/crates_rs/omega_types`). `omega_types` has no owner under `src/`; extracting it is what breaks the crates_rs ↔ runtime workspace cycle identified in `operads-crate-recensus-2019.md`.

3. **`omega_moscow_operads` dangling wiring; R03 classification owed.** The crate at `atlas/ANA-005-OPERADS/code/` declares seven non-Atlas path dependencies into a repo-root `code/rust/` tree that does not exist (`omega_operad_canon`, `engine_operad_theory`, `omega_operads`, `pfp_operads`, `omega_obstruction_transfer`, `engine_symbol_host_runtime`, `engine_types` — pre-reorganization names/addresses). Only `ana054_operads` (`../rust`) resolves. The crate cannot build as wired, and whether it is a canonical implementation, a duplicate, or historical evidence (R03 classification) is still undecided. No decoupling until that is decided.

4. **Reference-rewiring coverage debt from PR #2023.** The mechanical rewiring pass (commit `2e2056ac4`) covered only the `omega_engine/` and `src/` trees and only literal full paths. References in relative or partial form, and anything in trees outside that pass (e.g. `atlas/`, `fm/`, `experiments/`), are un-audited integration debt. Two custody-sensitive cases from that pass are dispositioned in the follow-up PR: `wire_pair_contracts.v1.json` (historical `producer_path` restored, new location in `current_path`), and `SOURCE.json` / `convergence_manifest.json` (left untouched as open/leave items — live-locator and generated-manifest roles; see the follow-up PR body for the reasoning).

5. **PR #2014 has merged; its path references ride on item 4.** PR #2014 (ANA-005-OPERADS foundations) was still open when PR #2023 was built and has since merged (verified 2027-01-01). It no longer needs a rebase, but any references it carried to pre-move operads locations fall under the un-audited debt in item 4.
