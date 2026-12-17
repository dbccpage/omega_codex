## D.1 Executive conclusion

The response rules allow only **UNRESOLVED** (equivalently: "packet statement / reported baseline, not MEASURED by this model") for the PR 1390 baseline figures, including "0 verified mathematical equivalences." **MEASURED is not allowed** because the measurement was not performed in this call; the packet itself says the campaign did not re-run the estate and lists those figures as "reported results." Nemotron's MEASURED label is therefore not permitted under the rule that MEASURED requires a measurement actually made. Flint's posture—using the figures as packet statements without a MEASURED label—is the allowed one.

An argument that depends on "0 verified equivalences" does **not** survive as an empirical justification if the label is UNRESOLVED. It can survive only as a conditional assumption: "if the reported baseline is accurate, then …" It cannot bear weight as an established fact about revision `e4afcfd7`. Any conclusion requiring zero verified equivalences as a premise is conditional and must be re-checked if the baseline is re-run.

Central conclusion: the Aleph **engineering repairs** in `production.py` (budget, resume, digest, packing, state file) should be **continued**, but the research inference from packing/digest metrics to mathematical equivalence—and specifically the claim that C0 subtree sharing or bucket-pair law detection is evidence for C4 shared laws and normal forms—should be **experimentally challenged**. In one particular respect: continue the `production.py` implementation, but experimentally challenge the inference from digest/packing metrics to mathematical equivalence.

## D.2 Established research

Brief, non-survey items. Every reference below is **unverified** (not opened in this call); DOIs/arXiv ids are not asserted.

1. **Equality saturation / e-graphs** — Tate, Stepp, Tatarchuk, Lerner, "Equality Saturation: A New Approach to Optimization," PLDI 2009. Unverified. Matters: intellectual background for the shared DAG / C0 subtree sharing in `pack_records`.
2. **egg** — Willsey et al., "egg: Fast and Extensible Equality Saturation," PLDI 2021. Unverified. Matters: named in the packet as a starting point; not adopted by Aleph.
3. **Typed anti-unification** — Plotkin (1970), Reynolds (1970). Unverified. Matters: background for `generalize.anti_unify` and the `T_i = F[theta_i]` law-instance claim.
4. **Library learning / DreamCoder-style compression** — Ellis et al. Unverified. Matters: background for the conjectured generating system `B = (G, Theta, C, R)`.
5. **LeanDojo** — Unverified. Matters: named Lean extraction starting point; not adopted.
6. **Minimum description length** — Rissanen (1978). Unverified. Matters: background for the "positive cost delta" conjecture.

## D.3 Comparison against Aleph

Using packet file and function names:

**Keep (existing implementation):**
- `production.py`: `pack_records`, `unpack_records`, `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards`, `_save_state` / `run_state.json`.
- `inventory.py`: `canon_module`, `module_components`, `dependency_fingerprint` (keeps `A.«B.C»` vs `A.B.C` distinct; fingerprint is invalidation, completeness is `closure_status`).
- `ir.py`: `DeclRecord`, `exact_key`, `type_key` (de Bruijn trees, binder names kept only in binder lists).
- `detect.py`: `bucket_pairs` with `max_pairs_per_bucket` (cap bounds emission, not the combinations loop).
- `generalize.py`: `anti_unify`.
- `ball.py`: `AlephIR.BallNormalForm` packing entry.

**Missing:**
- `normal_forms/` directory is absent; only `omega_engine_normal_forms/` exists.
- No executable normal-form contract evaluator: IRNF header comment says no bound local contract evaluator is supplied; BQNF verification_status is `absent`.
- No independent process and no independent implementation (packet: these are distinct).
- No Math ingestion; no calendar deadline in `production.py`; no total decoder for IRNF; no C4 evidence.

**Would duplicate an existing function (do not write):**
- A new combinations enumeration loop duplicates `bucket_pairs`.
- A new digest-only check duplicates `verification_report`'s `digest_only` path.
- A new state-file format duplicates `_save_state` / `run_state.json` (`checkpoint: complete`).
- A second `pack_records`/`unpack_records` or a second Python IR under `src/aleph/ir/` (that tree is a Rust crate at this revision).

## D.4 Mathematics

All formulas below are **not executed** by me unless a proof is given in the text.

**Definition (unexecuted).** Structural equality `N` erases binder names and compares de Bruijn DAGs. Let `q` be a protected question that depends on binder names or carrier identity.

**Counterexample (unexecuted).** `t1 = λx:A. x` and `t2 = λy:A. y`. Under binder-name erasure both have the same de Bruijn form, so `N(t1) = N(t2)`. But if `q(t)` reads the outermost binder name, `q(t1) = x ≠ y = q(t2)`. Thus `N` erases a distinction `q` still needs; the pair is an **obstruction witness**, not successful compression. This is packet claim 3.

**Formula (unexecuted) from `WeightProfile.lean`:** `SameProfile` is stated by cross-multiplication, `a/b = c/d` compared as `a·d = c·b`, without division.

**Proof (given here).** For `b, d ≠ 0` in an integral domain: `a/b = c/d` iff `a·d = c·b`. Proof: multiply both sides of `a/b = c/d` by `bd`; cancellation is valid because `b, d ≠ 0` and there are no zero divisors. This is a proof I actually give, so this algebraic equivalence is **PROVED within this response**. Its relevance to Aleph is limited: the packet states `WeightProfile.lean` does **not** state a gcd-1 primitive representative and is **not** an IRNF instance; a name match is not contract satisfaction.

## D.5 Positive example

One synthetic declaration → `pack_records` (shared DAG, optional string table, literal encoding, smallest encoding that unpacks to the same canonical records) → archive bytes. Running `ballc.py run` twice produced identical archive bytes, and `unpack_records` reproduced the input record. `verify --digest-only` exited 2 with `full_verification` false and with `record_reconstruction`, `kernel_replay`, and `mathematical_equivalence` all false.

This confirms the **engineering round-trip** and the digest-only refusal using `production.py` / `ballc.py`. It does **not** confirm the 49.85% figure or any mathematical equivalence.

## D.6 Negative example

**Assumption that fails:** equal shard digests (or equal packed bytes / round-trip records) imply verified mathematical equivalence.

**Counterexample (packet-reported, not measured by me):** the baseline reports 0 shard digest mismatches but 0 verified mathematical equivalences; a packed archive can round-trip records and still have no mathematical equivalence. Also, `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` and does not mention `FiniteCochain`; identifying those carriers is refused. So "same normal form / same period ⇒ same carrier" fails.

## D.7 Bounded experiment (not run)

**Inputs:** the four-module Ball fixture at revision `e4afcfd7` (avoid the refused demo names `Aleph.left` / `Math.right`); functions from `production.py`.

**Algorithm:**
1. Extract declarations from the fixture.
2. `pack_records` with shared DAG, optional string table, and literal encoding; record raw bytes, packed bytes, dictionary bytes.
3. Compute storage reduction.
4. `unpack_records` and compare canonical `DeclRecord`s to the input.
5. Run `verify_archive` in digest-only mode and full mode; read `verification_report` fields.

**Expected outputs:** packed bytes < raw bytes; storage reduction near 49.85% (to be confirmed, not assumed); record reconstruction exact; digest-only exits 2 with `full_verification` false and the other three checks false.

**How to check:** byte comparison, record equality, exit codes, JSON fields of `verification_report`.

**Success:** reduction reproduced and reconstruction exact. **Failure:** reduction differs, reconstruction mismatches, or digest-only does not refuse full verification.

**Resource bound:** wall-clock ≤ 30 minutes, memory ≤ 4 GB, with `budget_exhausted` using `DEFAULT_RUNTIME_BUDGET_S` (6 hours) as the outer cap. I do not claim to have run it.

## D.8 Recommendations

- **Continue existing implementation:** `production.py` repairs (`budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards`, `_save_state`).
- **Repair existing implementation:** document/enforce in `detect.py` that the emission cap bounds emission, not the `itertools.combinations` loop; clarify the `bucket_pairs` contract.
- **Prototype an alternative:** implement a bound local contract evaluator for one normal form (e.g., PDNF) under `omega_engine_normal_forms/` to make `verification_status` executable.
- **Investigate a mathematical obstruction:** test whether C0 subtree sharing predicts C4 shared laws on a bounded fixture; examine `no_partition_append_decoder` as an obstruction witness versus `combine_normalizeColumn`.
- **Defer pending evidence:** corpus-scale claims about the 190,773 Math files; the 49.85% and "0 verified equivalences" baseline figures.
- **Reject:** "0 verified equivalences" as a measured result in this call; digest agreement as proof of mathematical equivalence; a name match (`WeightProfile`) as an IRNF instance; a second Python IR under `src/aleph/ir/`.

## D.9 Claim classification

- "0 verified mathematical equivalences" (PR 1390 baseline): **UNRESOLVED** for this call (not measured by me; reported baseline). Non-claim: not a measurement of this campaign.
- 49.85% storage reduction: **UNRESOLVED** (reported; the fresh check does not confirm it).
- Record reconstruction exact on the synthetic declaration: **UNRESOLVED** for this call (packet-reported; I did not run `ballc.py`).
- `a/b = c/d` iff `a·d = c·b` (`b,d ≠ 0`): **PROVED** (proof given in D.4). Its use as an IRNF instance: **REFUTED** by the packet (not a gcd-1 primitive representative; name match ≠ contract satisfaction).
- Digest agreement ≠ mathematical equivalence: **UNRESOLVED** empirically by me; supported as a packet statement by the 0-mismatches / 0-verified contrast.
- C0 subtree sharing is evidence for C4: **CONJECTURED** (packet lists it as conjectural).
- Generating system `B` with `Decode(B, i)` equivalent and positive cost delta: **CONJECTURED**.
- Independent process = independent implementation: **REFUTED** by the packet (explicitly distinct).
- Emission cap stops the combinations enumeration: **REFUTED** by the packet (cap bounds emission, not the loop).

Non-claims: LeanDojo, egg, equality saturation, etc. are unverified starting points, not adopted; the architectural review is a document in the tree, not a new measurement; there is no calendar deadline in `production.py`.