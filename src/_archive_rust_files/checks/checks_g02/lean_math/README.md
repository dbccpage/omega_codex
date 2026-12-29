# Checked Lean definitions in Rust

## Index declarations at a Git revision

Build the CLI from the repository root. Run it from any directory in the same
checkout and give it a repository-relative path. The following commands save
the canonical Fermat index and check that a second scan produces identical bytes.

```sh
cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math
cli="${CARGO_TARGET_DIR:-code/rust/target}/debug/lean_math"
rev=30f151150780ac0669f06fff0af41d65627da3ae
src=fm/lean/Math/NumberTheory/FermatPrimes.lean
"$cli" scan --revision "$rev" --path "$src" > fermat-index.json
"$cli" scan --revision "$rev" --path "$src" --check fermat-index.json
python3 code/rust/checks/checks_g02/lean_math/test_scan.py "$cli"
```

The CLI resolves the commit once and reads the file from its Git tree. The
`lean_math.declaration_index.v1` JSON document covers one source blob. Every
declaration row shares its enclosing source and compiler records. These give
the commit, repository path, Git blob ID, SHA-256, ordered explicit import
names, implicit `Init` flag, nearest package toolchain pin, root compiler pin,
observed Lean version and compiler Git commit. Each row gives a qualified
source name, parser kind, explicit keyword and enclosing section modifiers,
one-based lines and a half-open UTF-8 byte span in the original blob.

The stock Lean parser indexes named source commands, including named instances
and declarations inside `mutual`. In `command₁ in command₂`, it examines both
commands in source order and carries the first command’s scope into the second.
A `partial` result carries the parser error
count, up to five sample diagnostics, and positions for unindexed commands.
Zero rows can accompany a partial parse. A complete syntax scan can still
contain declarations that require elaboration or have no Rust translation.
For an unreviewed blob, the scanner reads the import commands without loading
the named modules or elaborating the source.
`--check` exits unsuccessfully if any byte of the saved index differs.

If multiple registered paths coexist, the index records `ambiguous_paths`.
For a unique, completely parsed source with the reviewed digest, the CLI
runs the generator's compiler, equation exporter, Rust renderer and kernel
sample checks before marking a symbol `supported`. It probes the remaining
ordinary definitions in that module with the same equation exporter. Rows
record `unsupported` with a reason for a rejected definition, modifier or
declaration kind. A `proof` row identifies theorem syntax. Its elaboration and
axioms require a separate check. A definition awaiting a reviewed mapping
has status `unreviewed`. At the revision above the index
contains 86 theorems, 16 definitions and one named instance. Two definitions
have checked Rust mappings. The exporter rejects 13 definitions and accepts
the equations for `fact`, which has no registered mapping.

## Catalog a directory at a Git revision

`--root` writes one compact JSON object and LF per tracked regular `.lean`
path. The root is repository-relative and `.` selects the entire repository.
Paths are in UTF-8 byte order. Declarations within a file retain source
order. A repeated blob at two paths produces two records, each with its own
package pin and ownership evidence. The CLI reads the selected Git tree
even from a sparse or dirty checkout. It uses the pinned root Lean compiler
and Python 3 for repositories containing the Math placement ledger. For large
Unix directories it builds the same parser with the pinned toolchain's
`leanc`. The full checkpoint used scanner commit
`dfbc64d8ac98ec43019670af1e4705db2b2e3ac0`.

```sh
rev=365a377bea69e144fc0ebacd21646d61a21b590b
dir=code/rust/checks/checks_g02/lean_math
cargo build --offline --locked --release --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math
cli="${CARGO_TARGET_DIR:-code/rust/target}/release/lean_math"
"$cli" scan --revision "$rev" --root fm/lean/Math --summary math-summary.json >math.jsonl.part &&
  mv math.jsonl.part math.jsonl
"$cli" scan --revision "$rev" --root fm/lean/Math --check math.jsonl --summary replay.json >/dev/null &&
  cmp math-summary.json replay.json
python3 "$dir/check_catalog.py" math.jsonl math-summary.json
python3 "$dir/test_catalog.py" "$cli"
```

Each `lean_math.directory_source.v1` record has the source, compiler, parse
result and declaration spans described above. It also records the source
byte count, Git mode, package or source role, and placement. A confirmed
subject home comes from the pinned comparator and solution records, an entry-point
decision, or a digest-reviewed registered module. A candidate carries its
source anchor. The ledger's `required_path` records its physical placement
decision relative to Math. For example, a comparator can belong physically
in `ComparatorChallenges` and draw its mathematical subject from its paired
solution. Files without ownership evidence have an unresolved owner.
The subject table counts each file once, using the first component of a
confirmed home or the physical directory for a candidate or unresolved owner.
A dot identifies the root. For sources under `fm/lean/Math` the physical
directory is relative to the Math package, including on nested scans.

The summary binds the source commit and directory tree, compiler, producer
source hashes and SHA-256 of all uncompressed JSON Lines bytes. It counts
complete and partial parses, empty declaration lists, package files and
ownership states by subject. Counts absent from a subject are zero.
Only a successful run publishes the summary. A late `--check` mismatch or
worker failure can leave a prefix on standard output.
`check_catalog.py` independently enumerates the revision, reads each blob,
verifies its SHA-256 and the declaration spans and lines, and recomputes the
catalog digest and summary counts.

Every indexed declaration has one `disposition`. Checked mappings carry a
Rust symbol, exported equations and axioms, sample domain, resource bound
and Git identities for the matching Rust, values and available receipts.
The exporter runs only for a unique, digest-reviewed, completely parsed
registered source. Accepted equations without a mapping, exporter rejections,
explicitly noncomputable definitions, other rejected modifiers, definitions
awaiting review, theorem syntax and other named declarations each have a
separate count. The definition count covers the stock parser's `def` command,
including modified definitions. Abbreviations and named instances appear
under their own parser kinds in the other-declaration group. Partial files retain recovered declarations and diagnostics.
Imported custom syntax can leave declarations outside the stock parser's index.

List the definitions awaiting mapping review, including any with accepted
equations. Each result gives a navigable source line and the reason for review.

```sh
jq -r '. as $f | .declarations[] |
  select(.disposition == "pending_definitions" or .disposition == "equations_without_mapping") |
  [$f.placement.subject, $f.source.path, .line, .name, .disposition, $f.parse.status, .translation.reason] | @tsv' math.jsonl
```

At `365a377b`, the catalog covers **189,505 tracked paths** and
**3,314,678 indexed declarations** across 43 subject buckets.
Of 1,388,392 indexed definitions, two have checked Rust mappings and
1,025,489 are in the mapping review queue. That queue includes `fact`, whose
equations the exporter accepted. The exporter rejected 13 other Fermat
definitions. The syntax scan identified 362,839 explicitly noncomputable
definitions and 49 with other excluded modifiers.

The stock parser reported 175,566 partial files. Their recovered rows,
sample diagnostics and unindexed command positions are available in the full
catalog. The checkpoint records the 9,380 paths with zero indexed
declarations and the full per-subject counts.

[Full Math checkpoint](math-catalog-365a377b.json) · [Placement evidence](../../../../../fm/lean/Math/Placement/README.md)

## Generate checked Rust

`lean_math generate` reads a reviewed math source from a Git commit and compiles
those bytes in a fresh module directory using the root `lean-toolchain` and
only `Init`. The translation receipt records both the compiler actually used
and the source package’s `lean-toolchain` at the requested revision when that file is present.
The current source package is `fm/lean/Math`. Older revisions use `fm/lean/math`.
For the first edition these are Lean 4.33.0 and 4.34.1, respectively. The
exporter checks each declaration's module, type, safety, equations and axiom
dependencies before emitting Rust. It accepts raw natural literals and the
standard Lean Nat dictionaries for numerals, addition, multiplication and
exponentiation. It also accepts the corresponding direct Nat operations.
The fragment supports one natural-number input, literals through `u32::MAX`,
calls to earlier registered definitions, and structural recursion on the
immediate predecessor.

The first group evaluates `fermatNum n = 2^(2^n) + 1` and
`fermatProd 0 = 1`, `fermatProd (n+1) = fermatProd n * fermatNum n`.
Both Lean definitions have type `Nat → Nat` and an empty axiom list.
The Rust functions take a `u32` index and a caller-supplied bit limit.
They return an exact `BigUint` or a `NatLimitError`. Multiplication
and exponentiation check lower bounds on result size before allocating
a large product or power.

From the repository, with the pinned Lean compiler on PATH, write the
three generated files to a fresh directory.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math -- \
  generate --revision HEAD --decl OmegaCodex.NumberTheory.FermatPrimes.fermatProd --out target/lean-math-fermat
```

The generator emits the registered definitions in dependency order through
the requested declaration. `values.tsv` contains the input, Fermat number
and prefix product for each index from 0 through 11 when generating the
whole group. Before recording each value, the generator asks the Lean kernel
to check definitional equality between the source application and its compiled
numerical result. This runtime comparison covers those twelve inputs for
each declaration. `translation.json` binds the source path and SHA-256, Git
revision, Lean compiler, elaborated equations, output bytes and sample data.

The Rust unit tests compare both functions against the 24 Lean evaluations
and check the exact bit thresholds through index 14 against independent bit shifts.
The compiler replay checks both translation receipts at their recorded Git revisions.
Both revisions produce the same Rust source and the same twelve rows of reference values.
The two source commits must be available in the checkout.

```sh
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p engine_number_theory --lib fermat_tests
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math -- --include-ignored
```

The exporter and bounded arithmetic adapt the generator prototype at
`12dc27d70cc8b210c75d0b3f26a78f5042226d59`. The receipt and reference
values come from the pinned source used for this edition. The sample
comparison covers indices 0–11. A theorem relating evaluation of the Rust
implementation to Lean for all representable inputs remains open.
[Generated Rust](../../../math/number_theory/fermat.rs) · [First translation](../../../math/number_theory/fermat_translation.json) · [Math package translation](../../../math/number_theory/fermat_translation_v2.json)
