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

The five recovered cochain, history, minimax, rational-duality and transport
suites have unchanged Rust check sources and input closures across this main
update. Their enabled Lean runs are preserved in the predecessor completion
record. The H certificate correspondence requires its own clean source-bound
execution receipt, distinct from those predecessor records.

Main supplies the 70 LGGR graph entries. This review adds DER-15051 and two
links, with no terms-catalog changes or OWE closures. The integrated DAG has
3,637 nodes and 8,207 links. Passing the workspace checks is scoped software
evidence, not certification of every imported mathematical or empirical claim.
