# Wave T1 integration report (TFQM and PFP Rust)

Date: 2026-11-11. Base: origin/main `750d35e` (built on `f74d69d`, then main merged in; no Lean source of this wave changed in the merge, receipts were regenerated with the import-closure field). Branch: `claude/project-thread-0lequq`. Toolchain: Lean 4.33.0, core only, built with `lake`. Legacy sources, read-only: `theory_of_finite_quantum_mechanics@127b1519ded2786543d727ecb666dcdf079c1795` (TFQM, folders `dag/` and `code/` only) and `proposal_fidelity_protocol_pfp@8050c66900899771766f33e8f5fdd200b7dd9120` (PFP, Rust and contract files). The archived Genesis Lean (19L57G1@45bb09864f9b52ed5ecf66e977ca81f0ed623de7, under `atlas/finite_obstruction_calculus/genesis/`) is read for T01a.

Scope: the files rated 2 in the intake of 2026-11-10, 696 from TFQM and 456 from PFP Rust. This wave is the first of four (T1 finite structure, T2 quantum boundary, T3 kernels, T4 ledger and corrections). Ids are taken from the block DER-250 to DER-329 and OWE-80 to OWE-109; DER-196 to DER-249 and OWE-64 to OWE-79 belong to the parallel LGGR/PFP/CW waves C and D.

## 1. Result

Seven slices are built as seven new core-only Lean modules (401 theorems, 210 statement mutants) with four exact-arithmetic Python checks. Each module has a receipt written by `scripts/check_primitive_difference.py`, a mutation test, and one DERIVED node (DER-250 to DER-256). No module imports Mathlib. Every theorem's axiom set is within `propext` and `Quot.sound`; `Classical.choice`, `sorryAx` and `native_decide` do not occur.

Counts after the change: 448 nodes (was 441), 1355 edges (1322), 566 `requires_admission` edges (557), 376 DERIVED (369), 263 Lean modules in the inventory (256), 7045 theorems (6644), 369 perfected nodes in the tri-partite audit (362), 173 distinct Python check scripts (158), 264 registered checker modules (257). The count text in `dag/README.md` and in the DAG's `claim_hygiene_scope` is recomputed from these.

Each slice was written by one builder and attacked by a separate reviewer that did not write it, with the legacy sources, the module, the checks and the proposed node text. The reviewer tried to show a statement weaker than its text, a vacuous or self-restating theorem, an unused hypothesis, a wrong fixture, a mutant that fails for a reason other than being false, an axiom leak, or a Python check that passes a broken input. Round one: six slices VERIFIED with findings, T04 PLAUSIBLE. Each finding went back to the builder and the fix to the same reviewer. Final verdict of every slice: VERIFIED.

## 2. Slice table

| Slice | Module | DER id | Theorems | Axioms seen | Mutants | Python check | Review rounds |
|---|---|---|---|---|---|---|---|
| T01a | WitnessedDifference.PrimitivePassage | DER-250 | 64 | 64 {Quot.sound, propext} | 28 fail | none | VERIFIED (6 findings), VERIFIED |
| T01b | WitnessedDifference.SinkTotalisedDynamics | DER-251 | 71 | 25 none, 25 {propext}, 1 {Quot.sound}, 20 {Quot.sound, propext} | 37 fail | none | VERIFIED (5 minor), VERIFIED |
| T02 | WitnessedDifference.SignatureCensus | DER-252 | 29 | 18 none, 3 {propext}, 8 {Quot.sound, propext} | 28 fail | `scripts/check_signature_census.py` | VERIFIED (6 minor), VERIFIED |
| T03 | WitnessedDifference.SmithCertificate | DER-253 | 50 | 5 none, 13 {propext}, 32 {Quot.sound, propext} | 23 fail | `scripts/check_snf_certificates.py` (32 cases) | VERIFIED (1 major), VERIFIED |
| T04 | WitnessedDifference.F2WitnessTrichotomy | DER-254 | 64 | 5 none, 9 {propext}, 50 {Quot.sound, propext} | 26 fail | `scripts/check_f2_degree_tower.py` (50 cases) | PLAUSIBLE (1 major), VERIFIED |
| T05 | WitnessedDifference.GammaReconciliation | DER-255 | 76 | 10 none, 7 {propext}, 1 {Quot.sound}, 58 {Quot.sound, propext} | 41 fail | `scripts/check_gamma_reconciliation.py` (89 cases) | VERIFIED (1 major), VERIFIED |
| T06 | WitnessedDifference.GroupoidCoordinates | DER-256 | 47 | 18 none, 29 {propext} | 27 fail | none | VERIFIED (1 major), VERIFIED |

Mutants: statement mutations that must fail to compile (`OMEGA_TEST_LEAN_MUTATIONS=1`). After review, every mutation test names the declaration where the first error must land. In T04, T05 and T06 a mutant that drops a hypothesis or changes a statement also carries a refutation, `example (H : <mutated statement>) : False`, which is appended to the unmodified module and must compile; this shows the mutant is a false statement and not only a broken proof.

## 3. What each node carries

- **DER-250, PrimitivePassage.** Active obstruction of the nine-store passage state is the conjunction of four gates (retention, protection, declaration, zero declaration), and each gate is independent of the other three over arbitrary states. On states reachable from genesis, protection implies retention, so the retention gate is entailed there; the other three independences hold on reachable states with explicit histories. Retention and assertion are append-only, the asserted relation is irreflexive (through `PrimitiveDifference.Irrefl`), and either a same-level repair exists or every accepted same-level refinement fails to separate the pair (`repair_exhausted`, `two_rule`).
- **DER-251, SinkTotalisedDynamics.** A partial machine totalised by one absorbing sink: partial equivalence is behavioural equivalence of the totalised machine (DER-39), the shortest distinguishing word comes from DER-34, state-relative independence of two letters, trace classes in two modes with a three-state context fixture where a swap is not reused, and the depth-r bounded counter with its report separator.
- **DER-252, SignatureCensus.** Of the 64 retention signatures 19 are realisable and of the 32 functional signatures 20 are, each with a witness and each exclusion with a necessity argument through FunctionalClassification (DER-69). The Python check parses the witness tables from the Lean source and replays them.
- **DER-253, SmithCertificate.** A Smith certificate with supplied inverses (L U = I, V R = I) decides membership in the image by divisibility, gives torsion witnesses, H^2(RP^2; Z) = Z/2 from the WdpBatch2 tables, the Bockstein on cell fixtures, flat class counts, and the rank split identity (the degenerate scales a = 0 or b = 0 are admitted and certify nothing; the docstring says so).
- **DER-254, F2WitnessTrichotomy.** On an F2 board each verdict carries its witness: a nonzero entry of D1 D0 for an invalid board, a face with nonzero syndrome for local curvature, a separator for a closed non-exact residual, a primitive for an exact one. The weight-one repair cost is in Lean and close to definitional; the degree-tower values, phi and gamma are the Python check.
- **DER-255, GammaReconciliation.** Raw and quotient Gamma agree under a complete sign-vertex table and a Farkas certificate excludes extension; the residual-splitting sandwich (with the image condition the source replays); the 4/3 floor for contractive complements, attained; the closure premium 16/3 against 4, both attained; and the strict-decrease gate accepting a run whose Phi1 values are 2/2^n, positive at every step and below every positive rational.
- **DER-256, GroupoidCoordinates.** In a connected finite groupoid, a choice of connectors gives Hom(x, y) in bijection with Aut(root), compatible with identity, composition and inverse; a lawful table is accepted exactly when it satisfies the groupoid laws, and the connected-thin criterion recovers the C2 displacement of DER-02.

## 4. Legacy and plan claims found weaker or false

1. **Plan premise, T01a.** The plan said PrimitivePassage was absent from omega_codex. It exists in the Genesis archive (`atlas/finite_obstruction_calculus/genesis/lean4/Derivation/PrimitivePassage.lean`) and was missing only from the build. DER-250 is a core-only reconstruction of it. `docs/occurrence_ladder.md` cites `PrimitivePassage:retention_persists` and `PrimitivePassage:refineOk` as legacy sources; both names now also resolve in `WitnessedDifference.PrimitivePassage`.
2. **Archive `gate_retention_independent`.** True over arbitrary states only; its witness state is unreachable. Carried with the reachable-state scope named.
3. **Archive `two_rule` and `assert_transport`.** `two_rule` concluded from the extension alone and did not carry the same-level exhaustion its docstring cites; it now does. The designated-pair conjunct of `assert_transport` restated its own hypothesis; only the irreflexivity part is carried.
4. **PFP Bockstein text (`integral_chain_complex.rs`).** "Detects the 2-torsion" holds for Z/2 summands only; Z/4 gives Bockstein 0 (`moore4_bockstein_zero`).
5. **PFP Smith normal form.** The PFP code emits no inverses and does not check unimodularity; the L U = V R = I half has no PFP source. TFQM checks unimodularity by determinant.
6. **Residual-splitting statement, T05.** "C + L = I, C C = C, L d0 = 0 imply Phi1(x) <= ||L x||" is false as written (countermodel d0 = 0, C = I, L = 0, `sandwich_needs_image`). The source verifier also replays B = d0 F and C = B(U + HQ), which give the image condition the node carries.
7. **13-row system, T05.** It is a relaxation of LP4, not LP4; summing the rows gives 4s <= 3T at every scale. The closure-premium fixture cited at `solver_of_solvers.rs:1096` is in two tests, not at that line.
8. **Three meanings of one status label, T05.** The solver labels compare v* with v_closed, the DER-54 classifier tests d1 omega = 0 and membership in im d0, and `wdp_repair_policy.rs` uses ActiveClosureFailure for Gamma2 > 0.
9. **PFP mutation accounting, T01b.** `bounded_counter.rs`, `finite_continuation.rs` and `finite_simulation.rs` carry a mutation test that asserts `Ok(1).is_ok()` with the line "Mutation Accounting: killed=6"; `tests/core_category_theory/finite_continuation.rs` uses an undefined type and cannot compile at the pinned revision.
10. **Euler identity as evidence, T03.** The Euler identity follows from rank-nullity alone; agreement of the cell count and the alternating Betti sum is bookkeeping and cannot detect a wrong Betti number (Python case `euler:not_evidence`). DER-55's Euler theorems are such checks; its node text is left unchanged.

## 5. Not carried

- T01a: the thirteen-arrow station chain (prose), the Rust resource bounds and replay limits, the genesis-carrier behavioural quotient; no Python recomputation of the PFP parity corpus.
- T01b: the case b > r of the report separator (the source's clip admission is kept).
- T05: necessity of the vertex criterion (the Farkas lemma), LP strong duality, LP4 in the H parametrisation, the window lift, the 30-edge carrier (refused at the phi1 active-set cap), the replay, hashing and authority layers of `solver_of_solvers`.
- T04: Gamma as a Lean statement; the degree-tower values are checked in Python only.

## 6. Mapping pass

Before building, every rating-2 file was read in full in 25 mapping units, each compared with omega_codex main by name and by content. The unit maps are in `units/*.map.json` beside this report: one entry per input file and one per extracted result, with its Omega counterpart, a verdict (INTEGRATE_LEAN, INTEGRATE_CHECK, INTEGRATE_DOC, REFERENCE, DUPLICATE, SKIP), a slice and the overclaims found. They are the input for waves T2 to T4. One known error: the tfqm_other-0 map gives the Conf_2(K5) ranks backwards; the correct values are rank over Q 15, rank over F2 14, b1 = 6, with Z/2 torsion. Results owned by waves C and D (non-abelian holonomy, Hodge decomposition, frustration index) are marked REFERENCE with that owner.

## 7. Checks run

On the merged tree: `lake build` (all roots), `scripts/check_primitive_difference.py --receipt` for the seven modules, `scripts/validate_derivation_dag.py --run-checks`, the full `unittest` suite, the seven mutation tests with `OMEGA_TEST_LEAN_MUTATIONS=1`, the four Python checks and their tests, and every `run:` step of `.github/workflows/verify-genesis.yml` in order (results in the pull request).
