# Genesis math source collection

The local Genesis collection at `_genesis_lean_files/external/math` supplied 189,342 Lean files. Their original upstream revisions were not recorded at intake. The first Omega Codex import is commit `3e6152d11c3f3c06f2865aa267ba3e9db6918575`, with Git tree `9e026c4f2a024b43d06ec04f7a73668bd2b5d85f` at the historical path `fm/lean/math`. That tree includes the 135 additional Omega Codex files, bringing the count to 189,477, including the Lake configuration.

The Lean subject directories under `fm/lean/Math` use their original names, such as `Analysis/MutuallyUnbiased`. The historical [directory map](directory_moves.tsv) records both those names (`old_path`) and the snake_case destinations used at intake (`new_path`). The 35 corresponding directories in `code/rust/math` use snake_case and contain README files for locating future Rust work. The source collection has its own Lake package. Its default target is the `OAI.lean` aggregate. The parent FM checkpoint has a separate source census.

The [directory move](https://github.com/dbccpage/omega_codex/commit/566657d0f9a7eaa196091982afb66006a837f82f) preserved the Git contents and modes of all 189,541 files. The [import update](https://github.com/dbccpage/omega_codex/commit/e93595c34fda9ff242470dc219742c7b0dec0e16) changed 434,276 module references in 179,404 Lean sources. Across all 189,504 sources, every import that previously resolved inside the collection still reaches its corresponding file.

## Finding a file by subject

The [placement register](Placement/README.md) covers the 453 original root sources and pairs comparator challenges with their implementation modules. From the repository root, run `python fm/code/audit_math_placements.py --find mub` to see how related sources have different owners, or use `--list` for the full inventory.

## Omega Codex libraries

The root project and FM checkpoint both import `PhaseKernels.QiMatrixCayley` and `PhaseKernels.CayleyStep` from this directory. Run `lake build PhaseKernels` at the repository root or `lake build +PhaseKernels.QiMatrixCayley` from `fm/lean`. The Math package registers the same sources in its `phase_kernels` library. [PhaseKernels sources](PhaseKernels)

The root Lake project builds [DitaTorus](DitaTorus.lean), [Computation](Computation), [BornObserver](BornObserver), [NumberTheory](NumberTheory) and [FiniteToContinuum](FiniteToContinuum) directly from this directory with Lean 4.33.0. Their module names and proof bytes match revision `1d25e0c54c2da69c8f863c061ef705e0c9bd62cc`. Run `lake build DitaTorus Computation BornObserver NumberTheory FiniteToContinuum` at the repository root. The [receipt path map](../../../dag/derivations/lean_receipt_relocations.json) maps earlier receipt paths to these sources. Historical records retain the paths and hashes they reviewed. The [seven grade-one replays](../../../dag/derivations/integration/agent2_grade_one_remaining/math_pascal_layout) record the native Lean checks for this layout.

In the nested math package, the corresponding Lake targets are `DitaTorus`, `computation`, `born_observer`, `+NumberTheory.FermatPrimes` and `finite_to_continuum`. Before the PascalCase move, a scoped build with its Lean 4.34.1 settings compiled all 103 source files and their 67 local dependencies.

## Refreshing from upstream math repos and the history

`fm/code/refresh_math_repos.py` pulls the math checkouts under `C:\Users\a343o\source\repos`, checks each Lean file against its path here, and upserts: equal files stay, changed files are updated, new files are added, nothing is deleted. Give it one switch per source (`-math-constantterm`, `-math-openai`, ...) or `-full` for all of them plus a scan of this directory. Add `-dry-run` to see the counts without writing. Tests: `cd fm/code && python -m pytest tests/test_refresh_math_repos.py`.

[constantterm/gln](https://github.com/constantterm/gln) lands in [Gln](Gln) with its own imports prefixed `Gln.`, and builds as the non-default `gln` library. [Its license note](../_licenses/constantterm/README.md)

The [history](history) shards record every Lean file here: git blob hash, source, upstream commit, `first_seen_date` and `last_updated_date`. The date moves only when the bytes change, so `python fm/code/refresh_math_repos.py -changed-since 2026-12-30` lists what the AlephIR scrape has to read again. Files present before 2026-12-30 were seeded that day with source `omega_codex`, because their upstream revisions were not recorded at intake.

## Package provenance and checks

The dependency declarations and compatibility hook trace to revision `3344da59991ed94f9ba711217b29c1d760badfa6` of OpenAI's math repository. The nested toolchain pins Lean 4.34.1. Its manifest and all 28 patch files reproduce the upstream Git blobs. The library declarations in the local Lake configuration account for the directory names used here. Individual sources retain their author and license notices. [OpenAI package license](../licenses/oai/LICENSE) · [Source attributions](../licenses/README.md). [Upstream Lean package](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)

The intake checks covered destination paths and case, module ownership for the OAI aggregate, the Hodge challenge's relocated imports, the SheafCohomologyPair imports, and the original paths used by the enclosing repository. The full OpenAI package build and theorem checks remain deferred. In particular, the standalone Brownian motion sources refer to nine modules under the original `BrownianMotion` namespace, and the FLRW example refers to two `Physlib` modules whose named paths are absent from this intake. They are outside the default OAI aggregate's local import closure. Their original imports are retained for future dependency reconstruction.
