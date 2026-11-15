# Sources and verification scope

Inspected 2026-11-13. This design record is new; all historical sources, receipts, and manifests remain unchanged. No commit, push, PR, merge, hardware purchase, or external message was performed.

**Exact source pins**

| Repository | Revision inspected | Working-tree scope |
|---|---|---|
| `C:\Users\a343o\source\repos\omega_codex` | `51089225b5af46283e956ddc5c77ea1f445ffadb` | Clean before this record; new files only under this product-proposal directory |
| `C:\Users\a343o\source\repos\anomalon` | `a3303b18e23ca76ee95bdb864c8292b19657eda5` | No changes reported in the four requested legacy roots |

[source_pins.tsv](source_pins.tsv) records SHA-256 hashes of the raw inspected worktree bytes for 41 selected source files. These are new provenance pins for this proposal, not regenerated historical receipts. Windows line endings can make raw worktree hashes differ from Git blob or receipt hashes. Pinning a source is not verifying all of its claims.

**Disposition of the four legacy sources**

| Requested source | Evidence inspected | What this proposal adapts | What is not carried as established |
|---|---|---|---|
| `omega_engine/crates_rs/auto_p` | Manifest, crate root, parser dispatch, AST, PTIR bytecode/abstract-machine state, relational lowering, deleted-subsystem stubs | Parser/lowering organisation, one strict relational profile, versioning, explicit evidence boundaries | A finished general-purpose language, operational Lean bridge, or physical topological/quantum execution |
| `omega_engine/crates_rs/omega_atpu` | Manifest, README, request-bound rank checker, budget/outcome definitions, HDL documentation, UART wrapper and pin constraints | Proposer/checker split, exact kernels, bounded outcomes, potential FPGA continuation | Fresh execution results, a physically tested FPGA, or measured CUDA acceleration |
| `omega_simplex_autop` | AutoP definition and grammar/status/quarantine file | Small contract kernel, explicit external certification and language-profile boundary | That EBNF feature labels are current implementation evidence, or that descriptive-only restrictions permit a general executable language unchanged |
| `omega_simplex_cosmos` | Cosmos component catalogue, topological-architecture proposal, NF Q.01 draft passages | A shared representation across state, functions, relations, and execution | Claims that RAM disappears, network faults require no protocols, security failures are impossible, or quantum database semantics follow from terminology |

Some Cosmos component files such as the inspected `000_smploop.md` and `000_smplfunc.md` supply no substantive text. A filename or component name is not implementation evidence. The useful executable support for the language design comes from the Rust AutoP source and its narrow relational profile.

**Current Codex evidence used**

The [DAG](../../../dag/derivation_dag.json) was queried for current node statements and artifact owners. The then-current claim pages were preferred over broad historical prose when they differed. The [Atlas computation chapter](https://github.com/dbccpage/omega_codex/blob/9a6199e628c06f77fca7aa9ed64929b2484f94d7/atlas/archive/codex/07_own_language.md) records that the Omega Engine does not yet build from the Codex alone. The [physics chapter](https://github.com/dbccpage/omega_codex/blob/9a6199e628c06f77fca7aa9ed64929b2484f94d7/atlas/archive/codex/09_toward_the_cosmos.md) keeps finite comparisons separate from physical witnessing. The [obstruction chapter](https://github.com/dbccpage/omega_codex/blob/9a6199e628c06f77fca7aa9ed64929b2484f94d7/atlas/archive/codex/08_obstruction_geometry.md) itself flags differing triangle descriptions; this proposal does not reuse the disputed fixture labels as a new result.

PR #95 review note: main's Atlas consolidation relocated those chapters to
`atlas/archive/`; the links above now follow that preserved location. The raw
inspection pins retain their original paths and revision. The active account
is now [atlas/atlas.md](../../../atlas/atlas.md) with its claim ledger.

| Node / source | Actual statement used | Recorded axiom dependencies for the named declarations |
|---|---|---|
| DER-39, `BehavioralQuotient.lean` | `greatest_invariant_relation`: an observation-respecting action-invariant relation implies finite-word behavioural equivalence. `quotient_eq_iff_behavioral_eq`: quotient equality iff that equivalence | First: `[]`; second: `propext`, `Quot.sound` |
| DER-701, `PresentationIdentity.lean` | `univalent_at_iff_rigid`: the stated untruncated host-equality property at a presentation holds iff every automorphism is the identity. `identify_iff_iso`: equality in the presentation quotient iff an isomorphism exists | First: `[]`; second: `propext`, `Quot.sound` |
| DER-702, `Computation/ReachCertificate.lean` | `check_sound`: accepted move certificate implies `Reach (inRules RL) s t`. `check_complete`: every such reach has a finite accepted certificate | Both: `propext`, `Quot.sound` |
| DER-254, `F2WitnessTrichotomy.lean` | `separator_sound`: a transpose-kernel separator pairing to one excludes an image witness. `syndrome_gauge_invariant` requires the chain law. `witness_trichotomy` covers the declared finite board; `sectors_exclusive` requires a valid board | All four: `propext`, `Quot.sound` |
| DER-342, `EditableChordSquare.lean` | `assembles_iff_vertex_labels`; `minimumCost_spec` over permitted edge flips; `local_false_green_iff`; `repair_requires_breaking_flat_face` | First three: `propext`, `Quot.sound`; last: `propext` |
| DER-338, `HiddenChordSquare.lean` | `equal_finite_cost_iff`, `no_common_edit`, `observation_resolves_iff` for the two supplied hidden completions | First two: `propext`; last: `propext`, `Quot.sound` |
| DER-339, `PricedHiddenChordSquare.lean` | `cheapest_adaptive_policy`, `adaptiveOpt_eq_cheapest`, and `equal_unit_total_optimum` under the declared finite read model | Receipt records `propext`, `Quot.sound` for all nine module theorems |
| DER-340, `PricedObservation.lean` | `sufficient_iff_hits`; `adaptiveOpt_spec` characterises an attained least worst-case price among report-first correct finite trees; `adaptiveOpt_le_fixedOpt` | All three: `propext`, `Quot.sound` |

These dependency sets were read from the committed receipts, with theorem signatures/source statements inspected. Empty dependency sets do not eliminate the Lean type-theoretic host or the supplied model assumptions. Receipt dependencies are not a list of every scientific premise. The receipts name pinned `leanprover/lean4:v4.33.0`.

DER-340's status is specifically `LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS`. Its Rust checks cover receipt/statement/mutation artifacts; the generic independent Rust comparison OBL-04 remains owed. DER-339 has its own bounded Rust comparison. Do not conflate those two facts.

The existing chord-square test source compares parity methods to direct vertex-label search and describes the Lean census. This turn did not rerun it. The historical FPGA documentation reports 1,080 vector agreements, not a board experiment. No broad Rust workspace build, Lake build, legacy build, or hardware test was run for this documentation-only proposal.

**Checks actually performed for this design**

The tool-session calculation loaded the new TSV netlist, evaluated each named XOR gate in dependency order, and independently computed `r_ij = h_ij xor u_i xor u_j` from the edge endpoint list. It compared the five residuals and three parity outputs for all 32 edge words and 16 vertex-label words.

Result: **512 inputs, zero disagreements**. There were 16 input pairs with all residuals zero (eight exact edge words, each with two global-gauge-related labels), and 128 input pairs with both face defects zero (eight exact edge words times all 16 proposed labels). These different counts are an intentional check that existence of a fitting label is not confused with correctness of the supplied label.

All 16 gate triples, including the unused grounded gate, were checked against the four SN74HC86 pin groups, and against duplicate use of a package pin. The netlist hash and the SVG hash are recorded in [design_check.json](design_check.json). This was a finite combinational design calculation, not a new Lean proof, SPICE simulation, synthesis result, electrical timing check, firmware test, or performed witnessing. The physical 512-case run remains a proposed acceptance test.

The schematic was generated from those gate rows and the explicit controller/power schedule, then rendered for visual inspection. The SVG is the editable vector source; the PNG is a viewing copy. The power and GPIO assignments were compared with the manufacturer datasheets linked in [HARDWARE.md](HARDWARE.md).

The two worked hidden-chord cases were also independently enumerated over permitted edit masks and all 16 vertex labellings: chord 0 has the unique permitted successful edit `32`, and chord 1 has the unique permitted successful edit `01`, each of cost one. A local link check found no missing targets among the 21 Markdown file links checked at that point, and every literal DER/OWE/TFQ identifier in the proposal resolved in the current DAG. Git inspection confirmed the two source revisions remained the same and the legacy roots remained unchanged.

**External comparisons and limits**

Primary sources were checked for the relevant comparisons: [HoTT book](https://homotopytypetheory.org/book/), [Flix documentation](https://doc.flix.dev/), [differential dataflow](https://www.microsoft.com/en-us/research/publication/differential-dataflow/), [CMU proof-carrying-code bibliography](https://www.cs.cmu.edu/~fox/pcc-bib.html), [Gershenfeld's asynchronous logic automata](https://fab.cba.mit.edu/classes/862.22/notes/computation/Gershenfeld-2011.pdf), and [MIT Lincoln Laboratory's oscillator result](https://www.ll.mit.edu/r-d/publications/analog-coupled-oscillator-based-weighted-ising-machine). This is a targeted prior-art check, not an exhaustive novelty or patent search.

The NVIDIA skill catalog was checked; no specialist installation was needed for a discrete-logic design and a bounded hardware comparison. Official NVIDIA specifications support the named B200 scale comparison, not a benchmark of this proposed ATPU. Component allowances are estimates; the iCEBreaker listing's out-of-stock condition was observed on the inspection date. No shopping transaction was performed.
