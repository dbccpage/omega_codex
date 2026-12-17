## D.1 Executive conclusion

Continue the existing Aleph pipeline — `inventory.py`, `index.py`, `ir.py`, `ball.py`/`production.py:pack_records` — and repair one particular respect: candidate generation in `detect.py`. Do not replace inventory, indexing, or Ball packing; no measured obstruction to them is in the packet. The obstruction named in the packet is that `detect.py:631` walks `itertools.combinations` inside a bucket while `bucket_pairs`' `max_pairs_per_bucket` bounds emission, not enumeration. A type bucket of $n$ declarations therefore costs $\Theta(n^2)$ time regardless of the cap, and any corpus-scale claim built on it would either not finish or silently pretend to be exhaustive.

The cheap architecture that does not lie is: (1) keep package-aware module identity (`canon_module`, `package_ownership` reading `lakefile.toml`/`lakefile.lean` + `lean-toolchain` upward, empty package when absent) and toolchain isolation per package; (2) keep `dependency_fingerprint = H(dep-fp/v1, source digest, sorted child fingerprints)` as an invalidation key, not a completeness bit; (3) replace exhaustive bucket enumeration with indexed, bounded retrieval whose coverage fraction is reported, never implied to be 1; (4) keep Ball packing as storage compression of records (`P_i = G[\sigma_i]` at the record level) with `verified_pairs = 0` until a separate equivalence check passes — packing success is not $T_i = F[\theta_i]$ and not a normal-form contract satisfaction; (5) gate scale-up through designed stages of roughly 100 / 1,000 / 10,000 / 50,000 / 200,000 source files, each with explicit budgets (labelled as budgets, not measurements), a discovery metric, an acceptance criterion, and a stop condition. Do not launch S0–S4 from `ALEPH_IR_004_IMPLEMENTATION_ROADMAP.md` on the basis of this packet; this is a design, and the packet's figures (544 exported modules, 45,527 declarations, 18,180 theorem bodies, ~1.48 GB JSONL, 190,773 Math files awaiting, 0 verified mathematical equivalences) are a preserved baseline that this campaign did not re-run.

## D.2 Established research

All references below are from memory and were **not opened in this call**; each is marked unverified. They are starting points, not adopted commitments, per the packet.

- **"Better Together: Equality Saturation and E-Graphs" / egg.** Willsey, Nandi, Wang, et al., 2021, PLDI. DOI: 10.1145/3453483.3454036 — *unverified*. Matters here because e-graphs represent many equivalent terms in one structure with a stated rewrite set; that is the discipline Aleph needs for Equivalence IR: equivalence is relative to named rewrites and a checker, not to sharing in a DAG.
- **Anti-unification.** Plotkin, G. D., 1970, "A Note on Inductive Generalization"; Reynolds, J. C., 1970, "Transformational Systems and Applied Combinatory Logic." DOI for Reynolds: 10.1007/BFb0014774 — *unverified*. Matters because `generalize.py:anti_unify` computes least general generalizations of first-order terms; for dependent types the typed version must respect binder structure and de Bruijn indices, which is exactly where naive anti-unification over-erases (see D.6).
- **LeanDojo.** Yang, K., et al., 2023. arXiv:2306.08492 — *unverified*. Matters as an existing Lean interaction/extraction harness to investigate before building a second extractor; the packet names it as a name to investigate, not adopted.
- **Minimum description length.** Rissanen, J., 1978, "Modeling by Shortest Data Description." *Automatica* 14(5). DOI: 10.1016/0005-1098(78)90005-5 — *unverified*. Matters because Ball's packed/raw byte ratio is a two-part-code length for records; MDL discipline forces stating the code (generator + substitutions + residual) before calling a byte saving a mathematical compression.
- **Partition refinement.** Hopcroft, J. E., 1971, "An $n \log n$ Algorithm for Minimizing States in a Finite Automaton." DOI: 10.1007/BFb0027669 — *unverified*. Matters as the model for obstruction-aware refinement: split classes by a protected distinction $q$ until $N(x)=N(y) \Rightarrow q(x)=q(y)$ on the classes that matter, rather than merging first and apologising later.
- **Counterexample-guided abstraction refinement (CEGAR).** Clarke, E., Grumberg, O., Jha, S., Lu, Y., Veith, H., 2000. DOI: 10.1007/3-540-44577-8_9 — *unverified*. Matters because a candidate law from `detect.py` should be refined by a concrete counterexample (an obstruction witness $N(x)=N(y), q(x)\ne q(y)$), not by adding more pairs.

No survey is offered; each item is included only for the one obligation it discharges above.

## D.3 Comparison against Aleph

**Keep, unchanged in role:**

- `inventory.py:canon_module`, `module_components` — keeps `A.«B.C»` distinct from `A.B.C`. This is package-aware identity at the module level; retrieval keys must be built on it, not on raw strings.
- `inventory.py:dependency_fingerprint` — invalidation fingerprint `H(dep-fp/v1, source digest, sorted child fingerprints)`. Use it to skip re-extraction of unchanged subtrees and to key resume decisions; do not read completeness into it (`closure_status` carries that).
- `ir.py:DeclRecord`, `exact_key`, `type_key` — de Bruijn trees with binder names erased into binder lists. This is Structural IR already; retrieval signatures should be derived from these keys.
- `ball.py` / `production.py:pack_records`, `unpack_records`, `verify_archive` — shared-DAG + string-table + literal encoding, smallest encoding that round-trips. Keep as the record store. Raw JSONL (~1.48 GB baseline) is the current export, not a permanent mathematical store; Ball is the storage layer, JSONL the interchange.
- Production repairs: `budget_exhausted` (6-hour `DEFAULT_RUNTIME_BUDGET_S` from run start, no calendar deadline), `resume_reuse_decision` (all four digests — exporter, dependency, environment, artifact — must match), `verification_report` (`digest_only` ≠ `full_verification`; independent process ≠ independent implementation), `package_ownership`, `classify_shards` (refuses missing/digest-mismatched JSONL), `_save_state` (temp file + replace of `run_state.json`; invalid JSON or missing `checkpoint: complete` is not resumed). These are the failure-recovery contract for every stage in D.7.

**Missing / to repair:**

- `detect.py:bucket_pairs` enumeration bound. The emission cap does not bound the `combinations` loop at line 631. This is the one measured-by-review obstruction (architectural review in-tree; not a new measurement here) justifying a change.
- A stated equivalence and checker for Equivalence IR. `search` sets `verified_pairs = 0`; nothing in the packet discharges mathematical equivalence. `verify_archive` checks record reconstruction, not kernel replay or equivalence.
- A coverage report for retrieval: pairs examined / pairs in bucket, per bucket. Without it, "no law found" is indistinguishable from "search stopped early."

**Would duplicate existing functions (do not build):**

- A new module-identity or fingerprint scheme duplicating `canon_module`/`dependency_fingerprint`.
- A new packer duplicating `pack_records`/`unpack_records`.
- A new resume mechanism duplicating `resume_reuse_decision` + `_save_state` checkpoint discipline.
- A second Python IR under `src/aleph/ir/` — at this revision that is a small Rust crate, not a Python IR; do not invent one.

## D.4 Mathematics

**Definitions.** Let declarations be records $d_i$ with type tree $\tau_i$, body tree $\beta_i$, kind $\kappa_i$, head constant $h_i$, binder arity $a_i$, and dependency fingerprint $\phi_i$.

- (Storage compression) $P_i = G[\sigma_i]$ with a decoder reconstructing every $P_i$ exactly. Ball claims only this.
- (Law compression) $T_i = F[\theta_i]$: many theorems are instances of one law $F$ under typed substitutions $\theta_i$. This requires an equivalence check per instance; it is not implied by (storage).
- (Obstruction) $N(x)=N(y)$ while $q(x)\ne q(y)$ for a protected question $q$: $N$ erases a distinction $q$ needs. Such a pair refutes $N$ as a normal form for $q$; it is not a compression success.

**Theorem (bucket enumeration cost; proved here).** A bucket of $n$ records enumerated by `itertools.combinations` examines exactly $\binom{n}{2} = n(n-1)/2$ pairs, independent of any emission cap applied after enumeration.

*Proof.* `combinations` on an $n$-element iterable yields each 2-subset once; there are $n(n-1)/2$ of them. A cap applied to emitted pairs does not alter the generator's traversal. ∎

**Theorem (necessary-condition filter is completeness-preserving; proved here).** Let $\mathcal{P}$ be the set of pairs $(i,j)$ that `anti_unify` can generalize non-trivially (same kind, same head constant of type tree, same binder arity — conditions necessary for a typed anti-unifier to succeed on these trees). Let retrieval enumerate only pairs sharing the signature $s_i = (\kappa_i, h_i, a_i)$. Then retrieval misses no pair in $\mathcal{P}$.

*Proof.* If $(i,j)\in\mathcal{P}$ then $\kappa_i=\kappa_j$, $h_i=h_j$, $a_i=a_j$ by necessity, so $s_i=s_j$ and the pair is in the same signature bucket and is enumerated (subject to the budget in D.7). ∎

**Corollary (honest incompleteness).** Any further restriction — e.g. a hash-prefix of `type_key`, a size band, or a per-bucket examination budget $B < \binom{n}{2}$ — is *not* completeness-preserving in general. Its completeness is at most the reported coverage $B/\binom{n}{2}$ for that bucket, and exactly that fraction must be emitted with results. This formula is derived here, not executed against the corpus.

**Counterexample schema (obstruction).** Take $N$ = erasure of binder names plus head-constant signature. Two declarations with identical erased trees but different binder *types* in their binder lists have $N(x)=N(y)$ while the protected question "are these the same typed law?" has $q(x)\ne q(y)$. Hence $N$ is not a normal form for typed lawhood. This is the formal shape of the packet's warning that C0 subtree sharing is not evidence for C4 shared laws. (Schema proved by construction; no corpus instance is claimed here.)

## D.5 Positive example

Storage compression that does not overclaim, using packet-named material: the four-module Ball account reported with the baseline — 172 declarations, 567,793 raw bytes → 284,716 packed bytes, 49.85% reduction, record reconstruction reported exact. Two declarations whose trees differ only in binder names share DAG structure after binder-name erasure in `DeclRecord` trees (names retained in binder lists), so `pack_records` stores the shared subtree once and the differing binder lists separately; `unpack_records` reconstructs both canonical records. This is a genuine $P_i = G[\sigma_i]$ at the record level. It is *not* evidence that the two declarations are instances of one law ($T_i=F[\theta_i]$), and `search` correctly reports `verified_pairs = 0` for it. A second packet-named instance of the same discipline: `WeightProfile.lean`'s `SameProfile`, stated by cross-multiplication $a\cdot d = c\cdot b$ without division — a checkable equivalence on profiles that does not pretend to be the gcd-1 primitive representative of IRNF (`nf.derivation.irnf`, `verification_status: absent`). Both figures are packet-reported, not re-run here.

## D.6 Negative example

**Assumption that fails:** "capping emitted pairs bounds search cost, so bucket search is corpus-safe."

Refutation: by the theorem in D.4, a single type bucket with $n = 10{,}000$ declarations (plausible well below 190,773 Math files) forces $49{,}995{,}000$ pair examinations before `anti_unify` is even called, however small `max_pairs_per_bucket` is. The cap bounds output size, not time. Any stage plan that budgets retrieval as $O(\text{cap})$ is therefore unsound; retrieval must be budgeted as $O(\text{pairs examined})$ with the examination count itself capped and reported.

A second, mathematical obstruction of the same shape: the append obstruction `no_partition_append_decoder` in `0.8.1.0.8.PartitionAppendObstruction.lean`. The assumption "a partition normal form can be extended by appending a block and decoding" fails; the packet notes this is neither a reason to delete `combine_normalizeColumn` nor is the converse licensed. Likewise `Descends`/`adequate_iff_quotient` in `0.2.3.1.1.TransformationDescent.lean`: replacing `Descends` (fiber constancy, `Factors` of $p$ and $p\circ t$) with `adequate_iff_quotient` (a quotient endomorphism statement) changes the claim. Name-matching a Lean declaration to a contract — e.g. calling `WeightProfile` an IRNF instance — is refused by the packet and by the same logic here.

## D.7 Bounded experiment

**Status: designed, not run.** No execution is claimed.

**Inputs.** One package with a lakefile (so `package_ownership` is non-empty), $\le$ 1,000 source files, toolchain pinned by its `lean-toolchain`. Use the existing export path to JSONL shards; record `artifact_digest` per shard via `classify_shards`.

**Algorithm.**
1. Inventory with `canon_module`; compute `dependency_fingerprint` per module; skip re-extraction where fingerprint and environment digest match (`resume_reuse_decision`, all four digests).
2. Build signature buckets $s_i=(\kappa_i,h_i,a_i)$ from `DeclRecord`/`type_key` — an index over existing `index.py` outputs, not a replacement for it.
3. Within each bucket, enumerate pairs in a fixed order but stop at a per-bucket examination budget $B$ (e.g. $B = 200{,}000$ pair examinations per bucket — a *budget*, to be measured). Emit coverage $B/\binom{n}{2}$ per bucket.
4. Run `anti_unify` only on examined pairs; emit candidate laws with their substitutions and residuals.
5. Pack candidate records with `pack_records`; verify with `verify_archive` (record reconstruction). Report `verified_pairs` separately; expect 0 unless a kernel-replay/equivalence checker is wired in — do not upgrade `digest_only` to `full_verification` (`verification_report`).

**Expected outputs.** Shard JSONL + packed archive; per-bucket coverage table; candidate list with coverage annotations; run state with `checkpoint: complete` only at clean stage end.

**How to check.** `unpack_records(pack_records(records)) == records` canonically; tamper one shard byte → `classify_shards` must refuse; corrupt `run_state.json` → resume must refuse; kill mid-stage → restart must not reuse torn checkpoint.

**Success.** Stage completes within budget; coverage reported for every bucket (no bucket silently truncated); round-trip exact; zero digest mismatches accepted silently.

**Failure.** Any bucket exceeds examination budget without a coverage annotation; any resumed shard with changed digest; any claim of exhaustive search. Failure of a *candidate law* under kernel replay is a discovery (obstruction witness), not a pipeline failure.

**Resource bound (budgets, not measurements).** $\le$ 2 GB peak RAM (streaming extraction, signatures in memory, trees on disk); $\le$ 3× raw JSONL on disk for JSONL + packed + index; $\le$ 6 h wall clock per `budget_exhausted` default, checkpointed per shard.

**Stage gates (design only; budgets to be measured by a later run).** Derived disk anchor: baseline $\approx$1.48 GB / 544 modules $\approx$ 2.7 MB/module and $\approx$32 KB/declaration — *derived from packet figures, not measured here*; Math files may differ, so treat as planning budgets.

| Stage | Files | Peak memory (budget) | Disk (budget) | Compilation / extraction | Retrieval | Verification | Failure recovery | Discovery metric | Acceptance | Stop condition |
|---|---|---|---|---|---|---|---|---|---|---|
| G100 | ~100 | ≤1 GB | ≤1 GB | per-package toolchain; extract changed modules only (fingerprint) | signature buckets; $B$=20k/bucket | round-trip + digest | checkpoint per shard; torn state refused | candidates per 1k declarations, with coverage | round-trip exact; coverage table complete | any silent truncation or digest acceptance |
| G1k | ~1,000 | ≤2 GB | ≤5 GB | as above; parallel by package, isolated toolchains | $B$=200k/bucket | + spot kernel replay on candidates | resume only on 4-digest match | verified_pairs (expect small; 0 is honest) | as G100 + replay log | budget_exhausted hit with incomplete checkpoint |
| G10k | ~10,000 | ≤4 GB | ≤30 GB | shard-parallel; fingerprint skip rate reported | $B$ scaled; buckets >$B$ reported as partial | full `verification_report` fields populated | shard-level resume; `classify_shards` gate | obstruction witnesses found per candidate | coverage ≥ stated threshold or explicitly partial | bucket explosion: median bucket $\binom{n}{2} \gg B$ |
| G50k | ~50,000 | ≤8 GB | ≤150 GB | as above; no new extractor | retrieval cost measured vs $B$ | independent-process rerun of verifier (not independent implementation — label honestly) | as above | law candidates surviving replay per 10k decls | cost per verified pair within budget | cost/verified-pair exceeds budget by 2× |
| G200k | ~200,000 | ≤16 GB (streaming) | ≤600 GB | as above | as above; Math-scale buckets expected partial | as above | as above | same, corpus-wide | pre-registered threshold met | any stage's stop condition triggered upstream |

Each stage's numbers are budgets a later run must measure; none is a measurement from this packet.

## D.8 Recommendations

- **repair existing implementation** — Bound `detect.py:bucket_pairs` enumeration itself (examination budget + per-bucket coverage report), using signature buckets from `type_key`/kind/head/arity per D.4. Keep the emission cap as an output bound only.
- **continue existing implementation** — `inventory.py` (`canon_module`, `dependency_fingerprint`), `index.py`, `ir.py:DeclRecord`, and Ball `pack_records`/`unpack_records`. No measured obstruction justifies replacement.
- **continue existing implementation** — Production repairs: `resume_reuse_decision` (four-digest match), `classify_shards`, `_save_state` checkpoint discipline, `verification_report` honesty (`digest_only` ≠ `full_verification`), `package_ownership` with empty-package honesty.
- **prototype an alternative** — Signature-indexed retrieval layer over existing index outputs (D.7), evaluated at G100–G1k before any corpus commitment. Prototype only; do not replace `detect.py` wholesale until coverage/cost data exist.
- **investigate a mathematical obstruction** — For each candidate law class, seek obstruction witnesses $N(x)=N(y), q(x)\ne q(y)$ (typed binder distinctions, append obstruction, `Descends` vs `adequate_iff_quotient`) before promoting candidates to Equivalence IR.
- **defer pending evidence** — Any claim that the 45,527 declarations admit $B=(G,\Theta,C,R)$ with positive cost delta, that C0 sharing evidences C4 laws, or that detected patterns satisfy a normal-form contract (`nf.derivation.pdnf` draft, `nf.derivation.irnf` verification absent, `nf.change.bqnf` proposed/absent). Await G-stage measurements.
- **reject** — Treating Ball byte reduction, digest agreement, or an independent process as mathematical equivalence; treating `WeightProfile.SameProfile` as an IRNF instance; launching S0–S4 or Math ingestion (190,773 files) on this packet's authority (AuthorityEffect: None).

## D.9 Claim classification

- Bucket enumeration examines $n(n-1)/2$ pairs regardless of emission cap — **PROVED** (proof in D.4).
- Necessary-condition signature filter loses no anti-unifiable pair; further restrictions are completeness-bounded by reported coverage — **PROVED** (proof in D.4).
- Packet baseline figures (544/939 modules, 45,527 declarations, 18,180 bodies, ~1.48 GB, 0 verified equivalences, 190,773 Math files; Ball 49.85% on 172 declarations) — **UNRESOLVED** here: packet-reported, not re-run or re-measured in this call; not claimed as MEASURED.
- `detect.py` combinations loop is the binding retrieval obstruction at corpus scale — **SUPPORTED** by the in-tree architectural review cited in the packet; not independently measured here.
- Signature-indexed bounded retrieval keeps corpus retrieval within the D.7 budgets — **CONJECTURED**; budgets are labelled planning figures, not measurements.
- A generating system $B=(G,\Theta,C,R)$ with positive cost delta exists for the 45,527 declarations — **CONJECTURED** (packet lists it as conjectural).
- C0 subtree sharing evidences C4 shared laws — **UNRESOLVED**, and as a general inference **REFUTED** by the obstruction schema in D.4/D.6 (sharing after erasure does not preserve typed distinctions).
- Stage budgets (memory/disk/time per gate) — **CONJECTURED** planning budgets derived arithmetically from packet figures where noted; each must be measured by a later run.

**Non-claims.** No corpus run was launched; no Math files were processed; no Lean file was re-proved; no Rust checker was re-executed; no reference above was opened in this call (all marked unverified); Ball packing success is not claimed as mathematical equivalence, law compression, or normal-form contract satisfaction; retrieval as designed is explicitly not exhaustive search.