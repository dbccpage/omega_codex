# src/review — Archive Rust Salvage (temporary staging)

`AuthorityEffect: None.` This directory is a **temporary salvage home** for the
grade 4–5 Rust files from the 2026-12-25 archive review. Final homes are
decided in follow-up integration; nothing here is wired into a live crate and
no live importer was rewired in this pass.

## Method and evidence class

- Inventory (clone `ls-tree` at main `18e2e931`, cross-checked against an
  independent API walk): **2,442 `.rs` files** in scope —
  `rust_to_review` 35, `omega_engine_v0.0.2/ascent` 40,
  `omega_engine_v0.0.1` 2,366, `omega_engine_v0.0.0` **0** (that tree is
  Python-only; nothing to grade), `experiments/pdac_network_breach.rs` 1.
- Grading is by **code reading** (algorithms, tests as written, defect
  inspection), per Jeremy's rubric: 1–3 undergraduate-or-worse → delete unless
  vital; 4–5 graduate-level with ≥50% near-term use → salvage here.
- **Compile evidence: UNCHECKED for every file.** The local clone failed an
  execution-risk check, so no `cargo`/`rustc` was run on this content in this
  pass. Test counts below are `#[test]` counts in source, not passing runs.
  Several salvaged files import sibling modules outside their file
  (`crate::ascent::…`, PyO3, blake3, …): salvage is by extraction, not drop-in.
- Vitality: repo-wide code search found **zero** live references to
  `rust_to_review` / `oe_legacy` outside the archive and no live importer of
  any graded file. Nothing graded 1–3 was vital; nothing was kept in place.
- Duplicates: the five `.oe_legacy/` lead files (lefschetz_thimble,
  meron_cluster, meron_cluster_operations, ecalle_validator,
  omniversal_bridge) are **code-identical** to their `ascent/` counterparts
  after stripping comments (verified by normalized-text comparison); the
  ascent copies are canonical (they retain YAML headers). Legacy copies are
  in the deletion manifest as duplicates. One exact byte-duplicate pair was
  found across trees (`acceptance_gate.rs` in v0.0.1 and v0.0.2 ascent).

## Salvage ledger (32 files, moved byte-identical from the copies read)

| Salvaged copy | Grade | Why |
|---|---|---|
| rust_to_review/engines/reactor.rs | 4 | Real ED substrate: JW/BK transforms, Marshall unitaries, stoquasticity metric, Hubbard/SYK constructors, 36 tests. Defects: "magic" is off-diag Frobenius norm; Bogoliubov sign score computed on unrotated H (admitted in comment). |
| rust_to_review/engines/coend_sign.rs | 4 | Exact GF(2) sparse elimination: H¹(graph;Z₂) + cycle basis verified on tree/triangle/square/K₄; Z₂ cocycle construction. Stabilizer-entropy fn is an admitted proxy — drop on integration. |
| rust_to_review/engines/magic_gap.rs | 4 | Correct Pauli-sum stabilizer entropy (qubit + qudit WH cross-validated), [[4,2,2]] codewords, Haar sampling, 29 tests. |
| rust_to_review/catkit/grassmann.rs | 4 | Correct exterior algebra: wedge signs by swap count, Berezin integration, body/soul; exact integer sign combinatorics. |
| rust_to_review/catkit/dsl_gen.rs | 4 | Working free-monad DSL with categorical interpreters over exact i64; Aleph-IR-shaped. `define_signature!` macro is broken — finish or delete on integration. |
| omega_engine_v0.0.2/ascent/engine/reasoning/mcts.rs | 4 | Genuine UCB1 MCTS: progressive widening, parent-walking backprop (tested to root), per-domain trees. Needs 3 external types replaced. |
| omega_engine_v0.0.2/ascent/engine/reasoning/proof_state.rs | 4 | Float-free proof-state model: correct permutation parity (cycle decomposition), blake3 canonical hashing, JSON round-trip, legal-move generator, 19 tests. |
| omega_engine_v0.0.2/ascent/engine/pipeline/thermodynamic_gate.rs | 4 | Deterministic tier routing; correct VFE/KL check and Shannon entropy proxy; proptest coverage. "Thermodynamic" framing is decorative. |
| omega_engine_v0.0.2/ascent/engine/pipeline/hygiene_gate.rs | 4 | Working Python unused-import checker (alias/dotted/`__future__` handling) + serde_yaml frontmatter check — the Hella gate, near drop-in. |
| omega_engine_v0.0.2/ascent/engine/runtime/intern.rs | 4 | Header-integrity engine: header/body split, required fields, blake3 tamper detection, stamping. Discard the keyword-matching MargaritaSandbox half on integration. |
| omega_engine_v0.0.1/compiler/parser.rs | 5 | 2,701 lines, 68 tests; the archive's strongest single file. |
| omega_engine_v0.0.1/compiler/boundary_check.rs | 5 | 2,992 lines, 39 tests; GF(2) chain-complex rank + union-find cycle counting — exact mod-2 homology. |
| omega_engine_v0.0.1/compiler/lexer.rs | 4 | Compiler front-end, pairs with parser. |
| omega_engine_v0.0.1/compiler/string_diagram.rs | 4 | 2,640 lines, 45 tests. |
| omega_engine_v0.0.1/compiler/egraph.rs | 4 | E-graph implementation. |
| omega_engine_v0.0.1/compiler/codegen.rs | 4 | Code generation backend. |
| omega_engine_v0.0.1/compiler/emitter.rs | 4 | Emitter, pairs with codegen. |
| omega_engine_v0.0.1/compiler/ptir.rs | 4 | Typed IR core. |
| omega_engine_v0.0.1/compiler/eager_validator.rs | 4 | Eager validation pass. |
| omega_engine_v0.0.1/compiler/rewrite_proof.rs | 4 | Rewrite proofs with `to_lean4` export — direct One/Aleph Lean relevance. |
| omega_engine_v0.0.1/tcp_omega/frame.rs | 4 | Complete wire format, 14 tests. **Placeholder crypto**: coboundary signature is 32 zero bytes, HMAC key is a constant — replace before any real use. |
| omega_engine_v0.0.1/omega_engine/oe_adapters/lean4_bridge/compiler_bridge.rs | 4 | Real Lean bridge: tempdir + `lake build`, typed Verified/Failed/Timeout/LakeNotFound, 36 tests. |
| omega_engine_v0.0.1/omega_engine/oe_adapters/lean4_bridge/sentinel.rs | 4 | Zero-sorry scan + lake gate. |
| omega_engine_v0.0.1/auto_p_db/autopdb.rs | 4 | Real sqlx Postgres+SQLite DB layer (untested in source). |
| omega_engine_v0.0.1/auto_p_db/category_graph.rs | 4 | Category-graph query structure. |
| omega_engine_v0.0.1/auto_p_db/driver.rs | 4 | DB driver wiring for the auto_p_db cluster. |
| omega_engine_v0.0.1/auto_p_db/predicate_pushdown_naturality.rs | 4 | Real predicate-pushdown naturality (also the one non-trivial `.oe_legacy/database/` file — that copy is a duplicate). |
| omega_engine_v0.0.1/auto_p_db/query_containment_natural_transformation.rs | 4 | 1,623 lines, 26 tests; real Chandra–Merlin canonical-database + homomorphism search. |
| omega_engine_v0.0.1/auto_p_db/recursive_cte_initial_algebra.rs | 4 | Recursive CTEs as initial algebras. |
| omega_engine_v0.0.1/auto_p_db/recursive_queries_initial_algebras.rs | 4 | Companion recursive-query algebra. |
| omega_engine_v0.0.1/ascent/algebra/lambdas/l023_1/lefschetz_thimble.rs | 4 | Real Picard–Lefschetz numerics: Newton critical points, gradient-flow thimbles, residual phase, Hubbard log-det action, 10 tests. All f64/C64; Hubbard gradient is finite-difference (the known defect) — numerical evidence, not a certificate. Live thimble owners exist (`src/math/homology/lefschetz.rs`, `code/rust/solvers/solver_quantum_lefschetz_thimble.rs`); this is the numerics source of record, kept for reconciliation against them. |
| omega_engine_v0.0.1/ascent/algebra/lambdas/l097_3/meron_cluster.rs | 4 | Real Chandrasekharan–Wiese meron-cluster: Swendsen–Wang bonds + union-find, cluster flip, permutation sign, H¹ configuration graph, 62 tests — the largest test suite in the archive and the only full meron-cluster implementation in the estate (live code has meron field/time adapters, no cluster algorithm). Directly relevant to ANA-320-FSP. |

## Deletions (graded 1–3, non-vital, plus duplicates)

Full machine-readable list: **DELETION_MANIFEST.md** in this directory
(2,402 paths). Executed in this PR: only `experiments/pdac_network_breach.rs`
(grade 3 — sound greedy MFAS + DFS cycle detection on a hard-coded 6-node toy
graph, 5 tests, PyO3 glue with no crate; a competent graph exercise with no
live consumer and no unique mathematics). The remaining 2,401 deletions are
manifest-ready: the connector's per-file delete route cannot execute ~2,400
single-file commits in one pass, so they are staged for one local
`git rm` sweep (command in the manifest header) or a follow-up pass. **No
deletion below has been executed yet** — sources remain in the archive until
that sweep lands.

Family dispositions behind the manifest:

- `rust_to_review` other 30 files: grades 1–3. Named defects include
  `catkit/chain_complex_typed.rs` (d²=0 check composes the wrong matrices and
  passes vacuously), `catkit/sign_tracker.rs` (sign never flips in
  `multiply` — live bug), `catkit/substrate/expressibility.rs` (canned
  verdict strings, hallucinated module references, grade 1),
  `engines/categorical_z.rs` (mislabelled "Betti numbers"/"η-invariant",
  0 tests), `bin/run_reactor.rs` (include! of reactor.rs + demo printing
  "SIGN PROBLEM SOLVED!" unconditionally).
- `omega_engine_v0.0.2/ascent` other 35 files: grades 1–3, including nine
  6-line comment-only placeholders in `engine/runtime/` (grade 1) and
  metaphor-masked cores (`proof_mcts.rs` search always expands the root
  state; `reasoning_graph.rs` `score_node` measures line lengths).
- `omega_engine_v0.0.1` core (compiler/omega_engine/types/bin/lib.rs):
  everything not salvaged is grade 1–3 (all `mod.rs`/`re_exports.rs` 1–2;
  `compiler/light_cone.rs` and `predual_norm.rs` are one-line formulas with
  grand headers, grade 1; `types/ir.rs` a two-variant toy enum, grade 1).
- `omega_engine_v0.0.1/ascent` mass trees (`algebra/lambdas/**` ~1,544 files,
  `engine/`, `theory/`): graded at family level from a stratified sample
  (every ~60th file + all named leads read in full). Sample pattern is
  consistent: coherent, self-contained finite-math teaching modules
  (finite categories, abstract interpretation, observer stability) with
  small test counts, f64 throughout, no exact arithmetic, and canonical
  owners for the same mathematics already live in `src/math`,
  `code/rust/math`, and `fm/lean/Aleph`. Grade 3 family verdict (grade 1–2
  for the many 2–3-line `mod.rs` files): sound undergraduate-level work,
  <50% near-term use. The two grade-4 leads were extracted above.
- `omega_engine_v0.0.1/.oe_legacy` (719 files): flat header-stripped dump.
  Sampled files are duplicates or earlier variants of ascent modules
  (lead pairs verified code-identical); the rest follow the same family
  pattern. Grade 2 family verdict as a duplicate dump; all in the manifest.
- Lead-pair also-rans: `ecalle_validator` grade 3 (correct textbook Borel/
  Gevrey numerics, no near-term consumer), `omniversal_bridge` grade 3
  (orchestration over the salvaged backends, 4 TODOs; the
  `omega_engine/omniversal_bridge.rs` 2-line re-export shim is grade 1),
  `meron_cluster_operations` grade 2 (stringly-typed glue).

## Residuals / not done

- `omega_engine_v0.0.1/auto_p/` (8 files): **UNGRADED** — three files
  (ast.rs, autop_abadonna_mutator.rs, autop_distiller.rs) failed to fetch
  through the connector and the set was not read. Excluded from the
  deletion manifest until graded.
- Non-`.rs` content in the archive trees (including `.rlib` artifacts in
  v0.0.1) is out of scope per the commission and untouched.
- No file was compiled or test-run (execution-risk bar, above). Salvaged
  files must be cargo-checked at integration time, in their new homes,
  before any claim beyond this ledger.
- Deletion sweep for the 2,401 manifest paths is still owed (see above).
