# Quantum module routes: compilation prerequisite

## Source and failure

The base is PR #620's merge,
`582fcc28b9c34b811338b1a9b45472a05c930401`. The pending checked-GCD batch is
preserved separately at `9770c63af`; its consumer build reported 33 missing
modules in three unchanged quantum-physics source files. The parent source
bytes in that build match this base. Repairing those routes exposed one nested
missing module and 151 consequent
unresolved-symbol errors; the additional nested path is included here.
The GCD provider unit tests passed, but
its consumer tests cannot be called passing until this prerequisite is repaired.

The hosted Rust job builds the workspace's default members. Its green result
does not establish compilation of every imported crate. This repair checks
the actual `engine_quantum_physics` library explicitly and adds that library
check to the hosted Rust job.

## Repair and preserved scope

[The route list](quantum_module_routes.json) identifies all 34 destinations:
one child under `gravity/regge_walk`, 25 under `representations/mub`, seven
under `verification/quantum_import_finite_maps`, and the nested cyclotomic ring
module under `page_wootters_tsirelson_wigner`. The containing source files
are loaded through explicit paths after flattening. Their bare child-module
declarations consequently search the containing directory, while the child
files remain in the directories named above.

Add an explicit `#[path]` attribute at each child declaration, pointing to its
existing file. Preserve every file, module name, visibility and implementation.
A syntax-tree comparison verifies that all non-attribute top-level Rust items
in the four files retain identical bytes. Every named destination exists.

The four files' existing mathematical ownership findings remain open and dirty.
This prerequisite repairs module resolution; it does not resolve their tree-gauge,
purity-norm or cyclotomic-arithmetic findings. Their review hashes and evidence
coordinates must be refreshed with the discovery graph before publication.
Historical audit checkpoints and score receipts retain their bytes and scope.

## Verification

Run the following against the repaired source with one job and the existing
shared target cache, after checking other native builds:

```powershell
cargo check --offline --locked --manifest-path code/rust/Cargo.toml `
  -j 1 -p engine_quantum_physics --lib
```

Refresh the census at the implementation commit, then run `census.py --check`
and `inspection --check --require-complete`. Record the actual native result,
source identities and artifact bindings in `quantum_module_routes_receipt.json`.
No unit-coverage, theorem, physical or engineering-score promotion follows from
module resolution or type checking.
