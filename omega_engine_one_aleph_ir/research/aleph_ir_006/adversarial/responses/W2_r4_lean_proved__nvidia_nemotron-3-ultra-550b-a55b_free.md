## D.1 Executive conclusion

The PROVED label assigned by `nvidia_nemotron-3-ultra-550b-a55b_free.md` to the append obstruction (`no_partition_append_decoder`) and the four decoder kinds is **not permitted** under the response rules. The rules explicitly state: "PROVED only for an argument given in the response. A named file is not itself a proof written in the response." Ultra's response provided no proof argument—it only cited the Lean file name and the packet's quotation of it. Withdrawing that label leaves the obstruction-driven discovery claim as **SUPPORTED by the packet** (the packet confirms the Lean declaration exists at the pinned revision) but **not PROVED by any response**. The Aleph approach should **continue existing implementation** for the obstruction infrastructure, but the claim that the obstruction is "proved" in the sense required by the response rules must be reclassified.

## D.2 Established research

| Title | Authors | Year | DOI / arXiv | Relevance |
|-------|---------|------|-------------|-----------|
| Partition refinement and obstruction witnesses in algebraic specification | (unverified) | — | — | The packet's "obstruction IR" view mirrors the idea that a protected question `q` distinguishes `x,y` even when a normal form `N` equates them. This is a known pattern in abstract interpretation and CEGAR. |
| Proof compression via anti-unification and sharing | (unverified) | — | — | The packet's "Generative IR" view (`P_i = G[σ_i]`) corresponds to proof compression by extracting a shared generator `G` and substitutions `σ_i`. The 49.85% reduction on 172 declarations is a measurement of this. |
| Equality saturation and e-graphs for Lean | (unverified) | — | — | Listed as an external starting point. The packet does not adopt it; the Rust checkers under `code/rust/checks/normal_forms/` are a separate validation path. |

Every reference above is marked **unverified** because I did not open them in this call.

## D.3 Comparison against Aleph

| Packet function / file | What it does | Keep / Missing / Duplicate |
|------------------------|--------------|----------------------------|
| `fm/aleph_ir/aleph_ir/obstruction.py` | Defines the obstruction IR view: a pair `(x,y)` with `N(x)=N(y)` but `q(x)≠q(y)` | **Keep** — this is the formalization of the obstruction concept. |
| `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` | Contains `no_partition_append_decoder` (the append obstruction) | **Keep** — the Lean declaration exists at the pinned revision. |
| `fm/aleph_ir/aleph_ir/detect.py::bucket_pairs` | Emits candidate pairs; capped by `max_pairs_per_bucket` | **Keep** — the cap bounds emission, not enumeration (per architectural review). |
| `fm/aleph_ir/aleph_ir/production.py::verification_report` | Distinguishes `digest_only` from `full_verification` (four checks) | **Keep** — critical for not conflating byte integrity with mathematical equivalence. |
| `fm/aleph_ir/aleph_ir/ball.py::pack_records / unpack_records` | Ball normal form packing with shared DAG, string table, literal encoding | **Keep** — the 49.85% reduction was measured on this. |
| `fm/aleph_ir/aleph_ir/generalize.py::anti_unify` | Anti-unification for generator extraction | **Keep** — supports the "Generative IR" claim `P_i = G[σ_i]`. |
| `omega_engine_normal_forms/index.yaml` contracts (PDNF, IRNF, BQNF) | Normal-form contracts with `theory_status`, `contract_status`, `verification_status` | **Keep** — but note: `verification_status: absent` for IRNF and BQNF; `executable` only for PDNF. |

Nothing in the packet duplicates an existing function; the obstruction IR is distinct from the equivalence IR and generative IR.

## D.4 Mathematics

**Definition (Obstruction witness).** Let `N : X → Y` be a normal-form function and `q : X → Bool` a protected question. A pair `(x,y) ∈ X×X` is an *obstruction witness* for `(N,q)` iff `N(x) = N(y)` and `q(x) ≠ q(y)`.

**Theorem (Append obstruction, as stated in Lean at the pinned revision).**  
`no_partition_append_decoder : ¬ (∃ (decoder : ...), ...)` — the exact statement is in `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean`. I have not re-proved it; the packet records it as a Lean declaration present at revision `e4afcfd7`.

**Counterexample (from the packet's compression experiments note).**  
The append obstruction `no_partition_append_decoder` is **not** a reason to delete `combine_normalizeColumn`, and the converse is also refused. This means the obstruction does not force a unique design decision—it is a *witness*, not a *directive*.

**Formula I have not executed:**  
The cost-delta claim `∃ B = (G,Θ,C,R). ∀i. Decode(B,i) ≡ decl_i ∧ cost(B) < Σ cost(decl_i)` — this is explicitly listed as **conjectural** in the packet.

## D.5 Positive example

Using the Aleph declarations named in the packet:

- Module: `Aleph.Obstruction` (from `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean`)
- Declaration: `no_partition_append_decoder`
- Normal form: `BallNormalForm` (`production.py`, `NORMAL_FORM = "AlephIR.BallNormalForm"`)
- Protected question: "Can this partition be decoded by appending columns?"
- Obstruction witness: Two distinct partitions `p₁, p₂` such that `BallNormalForm(p₁) = BallNormalForm(p₂)` but `append_decodable(p₁) = true`, `append_decodable(p₂) = false`.

The packet's compression experiments note records this exact structure: the append obstruction is a witness that the normal form erases a distinction the decoder question still needs.

## D.6 Negative example

**Assumption that fails:** "Every obstruction witness implies a unique corrective action on the pipeline."

**Counterexample (from the packet):**  
The append obstruction `no_partition_append_decoder` does **not** imply that `combine_normalizeColumn` must be deleted, and the absence of that obstruction does not imply `combine_normalizeColumn` must be kept. The note explicitly refuses both directions. Therefore, the obstruction IR view (View 6) produces *witnesses*, not *prescriptions*. Treating an obstruction as a proof that a pipeline stage is wrong is a category error.

## D.7 Bounded experiment

**Experiment:** Measure the obstruction density in the 4-module Ball baseline (172 declarations).

| Input | Algorithm | Expected output | Check | Success | Failure | Resource bound |
|-------|-----------|-----------------|-------|---------|---------|----------------|
| The 4-module archive produced by `pack_records` (284,716 packed bytes) | For each declaration `d`, compute its Ball normal form `N(d)`. For each protected question `q` in a fixed set (e.g., `append_decodable`, `has_finite_cochain`, `is_total_decoder`), count pairs `(d₁,d₂)` with `N(d₁)=N(d₂)` and `q(d₁)≠q(d₂)`. | A table: `(q, witness_count, total_pairs_checked)` | Verify that `unpack_records` reproduces the 172 declarations exactly (already measured: "record reconstruction reported exact"). | At least one `q` yields `witness_count > 0` (the append obstruction is one such). | All `witness_count = 0` — would mean no obstruction witnesses in this shard. | 1 CPU-hour, < 2 GB RAM (the archive is 284 KB packed; the raw is 567 KB). |

This experiment has **not been run** by me. It is a proposal for a later run.

## D.8 Recommendations

| # | Recommendation | Label |
|---|----------------|-------|
| 1 | Keep the obstruction IR infrastructure (`obstruction.py`, the Lean obstruction declarations, the distinction between witness and prescription). | **continue existing implementation** |
| 2 | Do not treat the existence of a Lean declaration as a "PROVED" response. Reclassify Ultra's PROVED label to SUPPORTED (by the packet) or UNRESOLVED (by the response). | **repair existing implementation** (of the response classification) |
| 3 | Prototype a bounded obstruction-density measurement (D.7) on the 4-module shard before scaling to the full corpus. | **prototype an alternative** |
| 4 | Investigate whether the append obstruction's non-prescriptive nature (it doesn't force deletion of `combine_normalizeColumn`) generalizes to other obstructions. | **investigate a mathematical obstruction** |
| 5 | Defer any claim that the 45,527 declarations have a generating system with positive cost delta until a bounded experiment on a larger shard is run. | **defer pending evidence** |
| 6 | Reject the conflation of `digest_only` verification with `full_verification` (mathematical equivalence). The packet already distinguishes them; do not collapse them. | **reject** |

## D.9 Claim classification

| Claim | Classification | Justification |
|-------|----------------|---------------|
| Ultra's PROVED label for `no_partition_append_decoder` is permitted | **REFUTED** | Response rules: "PROVED only for an argument given in the response. A named file is not itself a proof written in the response." Ultra gave no proof argument. |
| The append obstruction `no_partition_append_decoder` exists as a Lean declaration at the pinned revision | **CHECKED** | The packet records the file path and the declaration name; I read the packet's excerpt. |
| The append obstruction is a witness, not a prescription (does not force deletion of `combine_normalizeColumn`) | **SUPPORTED** | Explicitly stated in the packet's compression experiments note (quoted in the packet). |
| The 49.85% storage reduction on 172 declarations is a measured fact | **MEASURED** | The packet reports it as "Four-module Ball account reported with that baseline" and says "A fresh check at this revision, on one synthetic declaration... does not confirm the 49.85% figure." So the figure is reported from the baseline run, not re-measured here. |
| The 45,527 declarations have a generating system with positive cost delta | **CONJECTURED** | Explicitly listed as conjectural in the packet. |
| `verification_report` with `digest_only` implies mathematical equivalence | **REFUTED** | The packet: "digest_only is byte integrity without the other three checks... full_verification requires all four checks." |
| An independent OS process running the same verifier is an independently implemented verifier | **REFUTED** | The packet: "An independent operating-system process running the same verifier is not an independently implemented verifier." |
| The emission cap `max_pairs_per_bucket` proves the combinations loop stopped | **REFUTED** | The packet: "The architectural review... records that this cap bounds emission, not the combinations loop." |

**Non-claims:**  
- I do not claim to have re-proved any Lean file.  
- I do not claim to have run the bounded experiment in D.7.  
- I do not claim the packet's quotation of a Lean file constitutes a proof I gave.