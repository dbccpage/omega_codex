# Current bindings after LGGR archive relocation

Main PR #350 (`176ac73aaa1d14a0c18083ca6b1b29a96efa88a1`) changed the archive
layout while the H review's full workspace checks were running. This folder
holds separate current records. The checked predecessor records and exports
in the parent folder remain unchanged.

The first three custody records map `atlas/archive/040_lggr/papers/` to
`atlas/archive/040_lggr/`, retain the original source revision and completion
flags, and list each changed current input. Relocated archive bytes are checked
against their earlier digests. Current test and canonical inventory digests are
recorded separately. Retained `source_execution` fields describe historical
foreign execution; this review does not replay that foreign runtime.

`synthetic_source_custody.json` retains the original figure custody checks. Five
removed `050_lggr_local_green_global_red` notebook variants differ in raw bytes
from the current `040_lggr` copies. Their exact bytes are retained as
`.ipynb.txt` evidence in `preserved_notebooks/`, extracted from the pre-relocation
Git snapshot and checked against the existing byte counts and SHA-256 values.
The original manifest is unchanged, and the other current source rows retain
their earlier hashes. The EPK test separately binds the current capture driver
and checks the historical reference's driver digest against retained Git bytes.

The existing native figure producer generated `synthetic_figures/` against the
current path layout and source closure. The old exports remain at their earlier
location. These are synthetic model outputs.

`remaining_bindings_review.json` lists 22 additional current bindings for the
19 D4/E1–E18 source checks, two F2 source closures and the carrier recovery.
Their source, certificate, fixture and theorem comparisons remain enabled.
The earlier Omega root edition is preserved in
`preserved_sources/lggr_earlier_omega_root.lean.txt`: 24,769 bytes, SHA-256
`841a9395e143ce7d50f38458dc3f265634dab872a21915c3c6cfbf1029c83778`,
extracted from `daa9cec2eb58801d859bf38ee8b737960dd1c066` and checked against
the original custody digests. It is a retained text record, distinct from the
published source edition. The F2 registration check reads its unchanged
historical manifest digest from that Git snapshot; it does not substitute a
digest from the rewritten current manifest.

The initial integrated full workspace audit found 44 failed tests. Its source
hashes and log are preserved separately. The pre-repair generated policy views
are retained in `audit_before_custody_repair/`. A source edit can make an older
gated execution receipt stale even when the formal statement is unchanged;
the regenerated current audit reports that status without rewriting receipts.

The regenerated audit has 755 `PERFECTED`, 23 conditional and 2,859
`NON_PERFECTED` nodes. DER-9127 is the one changed classification: its Lean
source and 24-theorem receipt are unchanged, while the corrected historical
manifest lookup changes its Rust check and makes the older execution receipt
stale. Its passing custody check is distinct from an enabled proof replay.
DER-15051 retains its matching clean H execution receipt.

The five recovered cochain, history, minimax, rational-duality and transport
suites have unchanged Rust check sources and input closures across this main
update. Their enabled Lean runs are preserved in the predecessor completion
record. The H certificate correspondence has its own clean source-bound
execution receipt at source commit `479fea01b95e5edde722f5d11f9255056ebd9a01`:
three tests passed, with no skips or failures. The initial failed registration
receipt is retained separately. This evidence is distinct from the predecessor
records and from broader workspace validation.

Main supplies the 70 LGGR graph entries. This review adds DER-15051 and two
links, with no terms-catalog changes or OWE closures. The integrated DAG has
3,637 nodes and 8,207 links. Passing the workspace checks is scoped software
evidence, not certification of every imported mathematical or empirical claim.
