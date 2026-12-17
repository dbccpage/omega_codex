## D.1 Executive conclusion

The central conclusion is that the existing Aleph approach should be **continued in its current form** as a structured record/packing pipeline, but it should **not** be treated as a complete mathematical-discovery IR. In one particular respect: continue the existing Aleph implementation, but repair or prototype around it so that expressions, types, proof terms, laws, operations, carriers, invariants, transformations, equivalence relations, witnesses, obstructions, and theories remain distinct. A packed archive that round-trips records does not thereby have reconstruction, kernel replay, or mathematical equivalence. Normal-form equality can also erase a distinction that an operation still needs.

## D.2 Established research

| Item | Title | Authors | Year | DOI/arXiv | Status |
|---|---|---|---|---|---|
| `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` | Factors, fiber and quotient constructions | Not stated in packet | Not stated | Not stated | Unverified; packet excerpt names the file, content not opened |
| `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` | Descends, Adequate, quotientStep, adequate_iff_quotient | Not stated in packet | Not stated | Not stated | Unverified; packet excerpt names the file, content not opened |
| `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` | Append obstruction and `no_partition_append_decoder` | Not stated in packet | Not stated | Not stated | Unverified; packet excerpt names the file, content not opened |
| `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` | SameProfile by cross-multiplication | Not stated in packet | Not stated | Not stated | Unverified; packet excerpt names the file, content not opened |
| `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` | `finSum_eq_period`, `CyclePeriod.period` | Not stated in packet | Not stated | Not stated | Unverified; packet excerpt names the file, content not opened |

The packet also names `fm/aleph_ir/pilot/Aleph_IR_NF.md` and `fm/aleph_ir/ALEPH_IR_004_ARCHITECTURAL_REVIEW.md`; I have not opened them. No DOI or arXiv id is stated in the packet for the Lean items above.

## D.3 Comparison against Aleph

The six views are research distinctions, not an authorized redesign.

- **Source IR**: Aleph `DeclRecord` stores module, name, kind, level parameters, type tree, body tree, binder lists, and dependency lists. Keep those fields. Missing: source text or source location is not stored. Package identity is available through `package_ownership`, which reads `lakefile.toml`, `lakefile.lean`, or `lean-toolchain` upward from the source directory. A proposal needing package ownership would duplicate `package_ownership`.
- **Kernel IR**: Aleph `DeclRecord` type tree and body tree use de Bruijn variables, sorts, constants, application, lambda, pi, let, nat, string, and projection. Binder names are erased from the trees but kept in binder lists. Keep the trees and binder lists. Missing: an explicit kernel replay obligation is not discharged by the record alone; `verification_report` has a `kernel_replay` check. A proposal needing kernel replay would not duplicate an existing function unless it also redefines the check.
- **Structural IR**: Aleph `pack_records` builds a shared DAG, an optional string table, and a literal encoding, and keeps the smallest encoding that unpacks to the same canonical records. `unpack_records` restores records. Keep the shared DAG, string table, literal encoding, and byte records. Missing: structural IR for laws and operations is not separated from record structure. A proposal that only repackages records duplicates `pack_records`/`unpack_records`.
- **Equivalence IR**: Aleph `verification_report` has a `mathematical_equivalence` check, but the preserved baseline reports 0 verified mathematical equivalences, and `search` sets `verified_pairs` to 0. Keep the check interface. Missing: no measured mathematical equivalence in the packet. A proposal that treats round-trip or digest agreement as equivalence duplicates an existing overclaim.
- **Generative IR**: Aleph `generalize.py` provides `anti_unify`. Keep anti-unification. Missing: a generator with a typed substitution and a residual is not present. A proposal that only performs anti-unification duplicates `anti_unify`.
- **Obstruction IR**: Aleph `obstruction.py` and the known counterexamples are present. Keep obstruction records. Missing: a formal obstruction IR is not present. A proposal that only names counterexamples duplicates the existing obstruction notes.

Additional Aleph objects:

- `DeclRecord`: keep all stored fields; missing source location.
- `canon_module`: keep structured identity so `A.«B.C»` and `A.B.C` stay distinct.
- `pack_records`: keep shared DAG, optional string table, literal encoding, and raw/packed/dictionary byte records; it does not discharge mathematical equivalence.

## D.4 Mathematics

Definitions, packet statements only; not executed.

- Let `N` be a normal form. `N(x)=N(y)` is normal-form equality.
- Let `q` be a distinction such as a carrier, invariant, or obstruction, with `q(x) != q(y)`.
- An obstruction witness is a pair with `N(x)=N(y)` while `q(x) != q(y)`.
- The proof-term compression claim is `P_i = G[sigma_i]`, with every `P_i` reconstructing.
- The law compression claim is `T_i = F[theta_i]`, where many theorems are instances of one law.
- A total decoder is not a quotient decoder. `Descends` is `Factors` of `p` and `p ∘ t`; `quotientStep` is an endomorphism of `Image p`.

Proof fragment: if `N` erases `q`, then `N(x)=N(y)` does not entail `q(x)=q(y)`. By definition of erasure, equal normal forms can have different values of a distinction that `N` ignores.

Counterexample, packet statement only: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`, but it does not mention `FiniteCochran`. Thus normal-form equality can hold while a carrier distinction remains.

## D.5 Positive example

Positive example: the structural IR representation applied to the bounded group `{Factors, Descends, Adequate, SameProfile}`.

Kept: each `DeclRecord`’s module, name, kind, level parameters, type tree, body tree, binder lists, and dependency lists. Also kept: the shared DAG, optional string table, and literal encoding built by `pack_records`; the raw, packed, and dictionary byte records.

Erased: binder names from the trees, but binder names remain in the binder lists.

Types survive: yes, type trees and sorts are kept in `DeclRecord`.

Reconstruction would require: `unpack_records` to reproduce the same canonical records, plus `exact_key` and `type_key` comparisons before and after packing.

Operations supported: constants, application, lambda, pi, let, nat, string, projection, and the operations named in the four declarations.

Representation cost: bounded by the four records; `pack_records` records raw bytes, packed bytes, and dictionary bytes. No corpus figure is claimed.

## D.6 Negative example

Negative example: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`, but it does not mention `FiniteCochran`.

The assumption that fails is: normal-form equality implies carrier equality. The pair has equal normal forms but retains a carrier distinction, so it is an obstruction witness, not successful compression.

## D.7 Bounded experiment

Experiment: bounded structural IR round-trip on the four named declarations `Factors`, `Descends`, `Adequate`, and `SameProfile`.

Inputs:
- The four declaration records for those names, or their canonical keys if full records are unavailable.
- Functions: `DeclRecord`, `exact_key`, `type_key`, `canon_module`, `dependency_fingerprint`, `pack_records`, `unpack_records`, `verify_archive`.

Algorithm:
1. For each input record, compute `canon_module` and `dependency_fingerprint`; record `closure_status`.
2. Build a list of the four records and call `pack_records`.
3. Call `unpack_records` on the archive.
4. Compare each output record’s `exact_key` and `type_key` to the input.
5. Call `verify_archive` using the recorded raw bytes, packed bytes, and dictionary bytes.
6. Do not use demo source paths or demo names `Aleph.left` / `Math.right`.

Expected outputs:
- `canon_module` distinguishes structured module identities.
- `dependency_fingerprint` values are stable for unchanged inputs.
- `unpack_records` reproduces the same canonical records.
- `verify_archive` reports record reconstruction and byte integrity; mathematical equivalence is false unless a separate equivalence check is run, because `search` sets `verified_pairs` to 0.

How to check:
- Compare `exact_key` and `type_key` before and after packing.
- Check that no input is missing and no demo refusal triggers.
- Check that archive bytes are deterministic if the implementation promises determinism; otherwise record bytes.

Success: all four records round-trip exactly, no demo refusal, and `verify_archive` reports record reconstruction and byte integrity.
Failure: any record mismatch, missing input, demo refusal, or false record reconstruction/byte integrity.
Resource bound: bounded by the four records; no estate extraction or Math ingestion.

I did not run this experiment.

## D.8 Recommendations

- **continue existing implementation**: keep the Aleph pipeline modules and interfaces, especially `DeclRecord`, `canon_module`, `pack_records`, `unpack_records`, and `verify_archive`.
- **repair existing implementation**: make `verification_report` clearly separate byte integrity, record reconstruction, kernel replay, mathematical equivalence, independent process, and independent implementation; do not equate an independent process with an independent implementation.
- **prototype an alternative**: prototype a structural IR that separates operations and laws from proof-assistant presentation, using the six research views as distinctions rather than as an authorized redesign.
- **investigate a mathematical obstruction**: investigate the carrier distinction in `finSum_eq_period` versus `FiniteCochran`.
- **defer pending evidence**: defer use of `nf.derivation.irnf` and `nf.change.bqnf` because their `verification_status` is absent; defer corpus-scale claims about the 190,773 Math files.
- **reject**: reject the claim that normal-form equality implies mathematical equivalence, and reject the claim that a packed archive with round-trip records has verified mathematical equivalence.

## D.9 Claim classification

| Claim | Label | Note |
|---|---|---|
| Aleph pipeline modules and functions listed in the packet exist at the pinned revision | SUPPORTED | Packet excerpt lists them; not independently opened. |
| `pack_records`/`unpack_records` round-trip a record | SUPPORTED | Packet reports a fresh check on one synthetic declaration; not re-run here. |
| Digest agreement implies record reconstruction, kernel replay, or mathematical equivalence | REFUTED | Packet: digest agreement is not reconstruction, kernel replay, or mathematical equivalence. |
| `N(x)=N(y)` implies `q(x)=q(y)` when `N` erases `q` | REFUTED | Counterexample: `finSum_eq_period` versus `FiniteCochran`. |
| `N(x)=N(y)` does not entail `q(x)=q(y)` when `N` erases `q` | PROVED | By definition of erasure: equal normal forms can have different values of an erased distinction. |
| `Descends` is a quotient decoder | REFUTED | Packet: total decoder is not quotient decoder; `Descends` is `Factors` of `p` and `p ∘ t`. |
| `finSum_eq_period` identifies `CyclePeriod.C1` with `FiniteCochran` | REFUTED | Packet: it does not mention `FiniteCochran`; identifying carriers is refused. |
| `SameProfile` is an IRNF instance | REFUTED | Packet: `WeightProfile.lean` does not state a gcd-1 primitive representative and is not an IRNF instance. |
| MIN and MAX have the additive repair licence stated for SUM, COUNT, and AVG | REFUTED | Packet: MIN and MAX are not given that licence. |
| Independent process running the same verifier is an independent implementation | REFUTED | Packet: `independent_process` is not `independent_implementation`. |
| The 45,527 declarations have a generating system `B = (G, Theta, C, R)` with `Decode(B, i)` equivalent to declaration `i` | CONJECTURED | Packet lists this as conjectural. |
| C0 subtree sharing is evidence for C4 | CONJECTURED | Packet lists this as conjectural. |
| A detected law pattern satisfies a normal-form contract | CONJECTURED | Packet lists this as conjectural. |
| Corpus-scale claim about the 190,773 Math files | CONJECTURED | Packet lists this as conjectural. |
| `P_i = G[sigma_i]` and every `P_i` reconstructs is proof-term compression | UNRESOLVED | Conditional claim; not established by packet. |
| `T_i = F[theta_i]` and many theorems are instances of one law is law compression | UNRESOLVED | Conditional claim; not established by packet. |
| The normal-form contracts `nf.derivation.pdnf`, `nf.derivation.irnf`, and `nf.change.bqnf` are established and authorized | UNRESOLVED | `pdnf` has `verification_status: executable` but `contract_status: draft`; `irnf` and `bqnf` have `verification_status: absent`; `bqnf` has `theory_status: proposed`. |

Non-claims:
- The six views are not an authorized redesign.
- Candidate generation can enumerate pairs inside a bucket; the emission cap bounds emission, not the combinations loop.
- Package identity is whatever the lakefile says; an absent lakefile leaves the package empty.
- Estate extraction and Math ingestion are out of scope for this campaign.
- Stages S0–S4 are proposed gates and have not been launched.
- A file that is not valid JSON, or that lacks `checkpoint: complete`, is not resumed.
- A missing input and a demo record exit 2.
- `verify --digest-only` exits 2 with `full_verification` false and record reconstruction, kernel replay, and mathematical equivalence all false.