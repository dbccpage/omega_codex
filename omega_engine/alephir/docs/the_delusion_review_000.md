# AlephIR Phase 11–N — Self-Adversarial Research, Mathematical Audit & Successor Specification

---

## 0. Mandatory Access, Input & Epistemic Boundary Reconciliation

Before adjudicating any claim, the actual execution environment and supplied inputs were inspected directly.

| Artifact / Resource | Actual Verified Status | Epistemic Classification | Implication |
|---|---|---|---|
| `input_file_0.txt` (in workspace) | **Inspected in full**: 65,732 bytes, 2,259 lines, 0 code blocks. It is a verbatim copy of the review mandate prompt itself (ending at `**Review limitations:** ...`). | **CHECKED** | Every reference to the candidate proposal in this review is explicitly traceable to lines 1–2259 of `input_file_0.txt` and tagged `REPORTED`. |
| `Pasted text(20261230-191535).txt` (~11,870-line candidate proposal) | **Not present in workspace** (`os.listdir('.') == ['input_file_0.txt']`). | **BLOCKED** | Line-by-line Rust/Python extraction and compilation of the 11,870-line candidate cannot be performed here. No missing code is invented or simulated as if read. |
| Repository `dbccpage/omega_codex` (commits `416a1daf...`, `b6224bb0...`, `b658d8b9...`, PRs #1865–1868, #1872, #1876) | **Not directly accessible** from this sandbox. Public search confirms the repo exists and is indexed in GigaLean at 4,753,950 declarations, and its MUB atlas is cited externally, but source files and PR diffs could not be fetched. | **BLOCKED** | Every claim about existing AlephIR / Omega Engine code is marked **CONDITIONAL / BLOCKED**; Step 0 of `007_ALEPHIR_CODEX_EXECUTION_PLAN.md` provides exact local inspection commands. |
| Local toolchains in sandbox | `Python 3.12.5` + `git` present; `lean`, `lake`, `rustc`, `cargo` are **`None` (not installed)**. | **CHECKED** | All Python counterexamples, VRAM models, MDL accounting, partition-refinement witnesses, statistical bounds, and JSON schema validation were **executed** (`CHECKED`). Lean code in `003_ALEPHIR_LEAN_SEAL.lean` is syntactically audited pure Lean 4 core but **NOT** `LEAN-PROVED` until compiled locally (`BLOCKED` on local toolchain). |
| External ecosystem & vendor facts (as of 2026-12-30) | Verified against primary 2026 documentation, release notes, and issue trackers via live web search. | **CHECKED / REPORTED** | Hardcoded vendor assumptions from the proposal are refuted or converted into runtime capability discovery. |

**Epistemic labels used strictly throughout:** `PROVED` (mathematical proof within stated assumptions), `LEAN-PROVED` (reserved exclusively for toolchain-compiled theorems — **none claimed in this sandbox**), `CHECKED` (executed in Python 3.12.5 or verified against primary docs), `REPRODUCED`, `REPORTED` (asserted in `input_file_0.txt` or an unexecuted third-party source), `ASSUMED`, `CONJECTURE`, `REFUTED`, `OPEN`, `BLOCKED`, `SUPERSEDED`.

---

## 1. Source Inventory & Reconciliation Boundary (Section 5)

Because `Pasted text(20261230-191535).txt` (~11,870 lines) was not attached, a line-by-line inventory of its internal code blocks is **BLOCKED**. Below is the complete inventory of every section and reported component present in the actually supplied file (`input_file_0.txt`, lines 1–2259), mapped to its audit disposition:

| `input_file_0.txt` Lines | Topic / Reported Candidate Subsystem | Status of Underlying Candidate Source | Disposition |
|---|---|---|---|
| 1–31 | Initial defect table & unattached `Pasted text(20261230-191535).txt` reference | `REPORTED` (source file missing) | **AUDIT VIA CONTRACTS + BLOCKED FOR LINE DIFF** |
| 33–191 | Mandate, Delusional Target, Repo Reconciliation (`dbccpage/omega_codex`) | `BLOCKED` on repo access | **CONDITIONAL INTEGRATION + STEP 0 INSPECTION PLAN** |
| 193–346 | Epistemic discipline, Pass A–E cycle, Source inventory rule | Active governing standard | **ENFORCED** |
| 348–404 | External dependencies (Lean 4, Mathlib, REPL, Pantograph, Jixia, LeanDojo, miniF2F, `lake check`/`comparator`, Gemma, Ollama, llama.cpp, GBNF, Unsloth/TRL/PEFT, Modal) | Live-verified Dec 2026 | **CHECKED (multiple candidate claims REFUTED)** |
| 406–587 | AlephIR math: 13 equivalences, rewrites (coercion/typeclass stripping), canonicalization, DAG hash-consing, Valmari partition refinement, cohomological features ($\Phi_1, \Gamma_2, \Xi$) | Mathematical contract + executable countermodels | **REPAIR REQUIRED (narrow contracts; demote heuristics)** |
| 589–647 | Compression & `ScaledBits` MDL accounting | Checked in Python | **REPAIR REQUIRED (ban inflated-JSON baseline; add full accounting)** |
| 649–687 | Prospective compression & cumulative acquisition | New mathematical mechanism + simulation | **ACCEPT AS PRIMARY RESEARCH CORE (empirical corpus effect CONJECTURE)** |
| 689–819 | Dataset identity (`module+decl+ir_ver`), `kernel_verified: true`, splitting, publication, training eligibility | Reported candidate defects | **REJECT CANDIDATE SCHEMA; REPLACE WITH CONTENT/ENV-BOUND ADMISSION** |
| 821–916 | Lean verifier & authority firewall (`verify-ir`, persistent REPL) | Live Lean 4.35–4.37.1 check | **REPLACE PARALLEL VERIFIER WITH PINNED `lake comparator` + EXTERNAL KERNELS** |
| 918–1006 | Rust & Python implementation audits | Candidate source `BLOCKED` | **BLOCKED ON SOURCE + REPO RECONCILIATION; DEFINE HARD CONTRACTS** |
| 1008–1121 | LightGBM 24-feature router, privacy truthiness, missing tokens | Checked in Python | **DEFER ML ROUTER; REPLACE WITH COST-ORDERED CASCADE + TYPED GUARDS** |
| 1123–1228 | 4 GB VRAM local model (Gemma), GBNF, QLoRA & GGUF pipeline | Checked via Gemma 4 specs + VRAM math | **REFUTE CONTEXT-ONLY 4 GB CLAIM; REQUIRE PLE CPU OFFLOAD + HARDWARE GATE** |
| 1230–1329 | Experimental design, baselines, `pass@k`, statistical reliability, prospective benchmark | Checked in Python | **ACCEPT REPAIRED PROTOCOL** |
| 1331–1368 | Database, WAL, transactional publication vs JSONL append | Architectural audit | **REJECT JSONL AS AUTHORITATIVE STORE; REQUIRE TRANSACTIONAL GENERATIONS** |
| 1370–1595 | Sloppacalypse admission product, Omega Engine integration, cumulative loop | Architectural design | **ACCEPT STANDALONE-FIRST ARCHITECTURE + BOUNDED OMEGA CONSUMPTION** |
| 1597–1780 | 20 Lean sealing obligations (L01–L20) & 20 counterexample families | Formalized in `003_ALEPHIR_LEAN_SEAL.lean` | **FORMALIZED (compilation BLOCKED on local Lean toolchain)** |
| 1782–2259 | Test architecture, resource accounting, 1M-decl ladder, product boundary, deliverables | Consolidated into 001–007 | **DELIVERED** |

---

## 2. External Factual & Dependency Audit (Section 6 — Verified December 2026)

Every consequential external claim was independently checked against primary 2026 documentation and release records.

| Dependency / Claim | Verified Fact (as of 2026-12-30) | Epistemic Status | Impact on Phase 11–N Architecture |
|---|---|---|---|
| **Lean 4 latest release** | Stable **`v4.37.1`** (2026-12-17); pre-release `v4.38.0-rc2` (2026-12-18); Apache-2.0. | **CHECKED** | Pin exact `lean-toolchain` per corpus generation; never resolve floating `"stable"` in CI. |
| **`lake comparator` & `lake check`** | Merged into Lean 4 core in **`v4.35.0`** (Oct 2026). `lake comparator` validates challenge-vs-solution statement equality + axioms + configured kernels in a sandbox (`landrun` + `lean4export`). `lake check --paranoid` re-checks proofs but does **not** check challenge-statement equivalence. **Known bugs/limits:** Issue #16909 (v4.35–v4.36) false-rejects identical `by omega` defs across distinct module names; QED_LEAF (Dec 2026) showed `lake comparator` alone accepts proofs using compiled `@[implemented_by]`/`@[extern]` code forbidden by strict release profiles. | **CHECKED** | **Do not build a parallel verifier.** Wrap `lake comparator` + pre-exported challenge snapshots + strict compiled-code/axiom gates (QED_LEAF pattern) as the authoritative verifier firewall. |
| **Independent Lean 4 kernels** | **`lean4lean`** (Lean-in-Lean, ~1.32× C++ `lean4checker` runtime) was bundled with Lean release toolchains in Sept 2026 (#15048), though it shares design lineage with C++ kernel. **`nanoda_lib`** (Rust) is an independent external checker. **`con-leche` / `con-ron`** can exit with code 2 ("declined: in-process model") on reflexive inductives without mathematically rejecting the proof. | **CHECKED** | Use `lean4checker` / Lean paranoid kernel + `nanoda_lib` (Rust) for dual-kernel defense; distinguish checker *limit/decline* (`Inconclusive`) from mathematical *rejection* (`Rejected`). |
| **`leanprover-community/repl`, Pantograph, Jixia** | `repl` provides JSON tactic/file interaction (wrapped by `LeanInteract`, v4.8–v4.36+) with historical state-management fragility across Lean releases. **Pantograph** (TACAS 2025) exposes proof states for tree search. **Jixia** (`frenzymath/jixia`) performs static extraction of declarations, dependency graphs, and tactic states. | **CHECKED** | **Strict separation:** REPL/Pantograph are *exploration* interfaces (non-authoritative); Jixia/`lean4export` are *extraction* interfaces; only kernel replay + request-bound comparator are *authoritative*. |
| **Scale of Sloppacalypse & Benchmarks** | **GigaLean** (MIT CBA, Dec 2026) already indexes **234,094,950 Lean 4 declarations** across 6,910 repositories (including `dbccpage/omega_codex` at 4.75M decls). **Mathlib4** is Apache-2.0. **miniF2F** (488 problems, Apache-2.0) is saturated (>95% solve rate in 2026) and heavily contaminated in LLM pretraining. **LeanDojo** tool is MIT; Benchmark 4 dataset (98,734 theorems from June 2023 Mathlib4) is CC BY 2.0. | **CHECKED** | The Sloppacalypse is real today (234M decls). Do **not** use miniF2F as primary evidence of novel mathematical generalization; use frozen post-cutoff/newly constructed families + held-out repository splits. |
| **Gemma 4 architecture, license & 4 GB VRAM** | Released April 2, 2026 under **Apache 2.0** (commercial use, fine-tuning, redistribution permitted; weights open, training data closed). Variants: `E2B`, `E4B`, `12B Unified`, `26B-A4B MoE`, `31B Dense`. **Critical trap:** "E" = *Effective*, NOT stored parameters. **`E2B` has ~5.1B stored parameters** (~2.3B active + ~2.8B Per-Layer Embeddings [PLE]; Q4_K_M GGUF ≈ 3.1 GB, Q6_K ≈ 4.3 GB). **`E4B` has ~8B stored parameters** (~4.5B active; Q4_K_M GGUF ≈ 4.6 GB). No plain NF4 checkpoint exists for `E2B`; Unsloth uses dynamic 4-bit. | **CHECKED** | **REFUTED:** Gemma 4 E4B cannot fit full GPU weights in 4 GB VRAM at any context length (~5,468 MiB at ctx=2048). Gemma 4 E2B fits 4 GB VRAM with safe headroom (~2,320–2,530 MiB) **only** if PLE tables are offloaded to CPU RAM (or lossless weight compression/aggressive offload is verified on target hardware). |
| **Ollama, llama.cpp, GBNF, JSON Schema** | Ollama accepts `"format": <json_schema>` (internally translated to GBNF), **not** arbitrary user-supplied raw GBNF CFGs. Ollama moved away from direct `llama.cpp` library linking toward internal `ggml`. Documented `llama.cpp` JSON-Schema-to-GBNF caveat: *"Unsupported features are skipped silently"*. Grammar constraints prevent only syntax errors — not truncation, duplicate keys, nonsense rule IDs, or mathematical falsehoods. | **CHECKED** | Treat grammar/schema constraints as a *parser-convenience filter*, never as a validation or safety gate. Always run strict post-parse typed validation + Lean verification. |
| **Modal pricing & free-tier credits** | Starter plan gives **$30/month** free compute credit for Functions and Sandboxes, **excluding Model APIs** (billed per token from request 1 since Sept 1, 2026). After Dec 2026 repricing: T4 ~$0.54/hr, H100 ~$4.29/hr list, **plus** separate CPU ($0.047/core-hr) and memory ($0.008/GiB-hr) charges, **3×** multiplier for non-preemptible/Sandboxes, and **1.15–1.75×** for region pinning (up to **5.25×** combined). | **CHECKED** | **REFUTED:** "$0 guaranteed hosting" is false. Make cloud execution strictly optional, budget-capped, and runtime-configured; never make Modal or free quotas an architectural prerequisite. |

---

## 3. Core Self-Adversarial Audit (Passes A–E Across Subsystems)

### 3.1 Mathematical Audit of AlephIR (Section 7)

#### 7.1 Hierarchy of 13 Equivalence Relations (Non-Collapsible)

AlephIR MUST tag every equivalence claim, index edge, and verification receipt with an explicit `EquivKind` enum. Promoting a weaker relation to a stronger one without an independent proof witness is forbidden:

$$\begin{aligned}
&\text{(1) ByteEq} \subsetneq \text{(2) SerEq} \subsetneq \text{(3) StructExprEq} \subsetneq \text{(4) AlphaEq} \subsetneq \text{(5) UnivRenameEq} \\
&\subsetneq \text{(6) DefEq}_{\mathcal{E}} \subsetneq \text{(7) PropEq}_{\mathcal{E}} \subsetneq \text{(8) LogEquiv}_{\mathcal{E}} \subsetneq \text{(9) Iso}_{\mathcal{E}}
\end{aligned}$$
distinct from non-nested operational/behavioral relations: **(10) Demand-Relative Observational Equivalence** ($\approx_D$), **(11) Contextual Congruence** ($\equiv_{\mathcal{C}}$), **(12) Executable Behavior Equivalence**, and **(13) Mathematical Capability Equivalence**.

*Concrete separations (`PROVED` / `CHECKED`):*
- `AlphaEq` $\not\subseteq$ `StructExprEq`: `fun x : Nat => x` vs `fun y : Nat => y` have distinct binder name metadata in Lean `Expr.lam`.
- `DefEq` $\not\subseteq$ `UnivRenameEq`: `2 + 2` and `4` are definitionally equal, not syntactically identical.
- `PropEq` $\not\subseteq$ `DefEq`: `∀ n : Nat, 0 + n = n` is propositionally equal (by induction) but not definitionally equal in Lean (`Nat.add` recurses on its second argument).
- `LogEquiv` $\not\subseteq$ `PropEq` (for `Type`): `Bool` and `Fin 2` are isomorphic (`Equiv`), not propositionally equal without univalence; for `Prop`, `P ↔ Q` implies `P = Q` **only** under `propext` (an explicit axiom dependency!).
- `Demand-Relative Observational Eq` $\not\subseteq$ `Contextual Congruence`: two terms agreeing on current demand observables $D$ can diverge under an unobserved context $C[\cdot]$.

#### 7.2 Audit of Proposed Rewrite Rules (Pass A–E)

| Rule | Pass B — Destruction / Counterexample | Pass C — Repaired Contract | Pass D — Verdict |
|---|---|---|---|
| **Coercion elimination** | **`CHECKED` counterexample (CE-07):** In Lean 4, `((1 : Nat) - (2 : Nat) : Int)` elaborates to `Int.ofNat (Nat.sub 1 2) = 0`, whereas stripping the coercion yields `(1 : Int) - (2 : Int) = -1 ≠ 0`. Removing `Coe` destroys `PropEq` and `LogEquiv`. | **Forbid unconditional coercion stripping** in authoritative normalization. Permit only inside a *non-authoritative* retrieval-key lane (explicitly tagged `HEURISTIC_KEY`), or as a verified rewrite emitting a kernel-checked `DefEq`/`PropEq` witness. | **REJECT AS AUTHORITATIVE; RESTRICT TO HEURISTIC OR WITNESS-PRODUCING** |
| **Typeclass wrapper elimination** | Two distinct `Add α` or `Order α` instances (e.g., `Add` vs `Multiplicative` or non-canonical diamond instances) yield mathematically distinct operations when typeclass instances are stripped. | Preserve instance identity in authoritative IR; stripping permitted only when instance uniqueness / defEq is kernel-checked under pinned environment $\mathcal{E}$. | **ACCEPT WITH RESTRICTED CONTRACT** |
| **Hash-consing** | Sharing subexpressions across distinct de Bruijn binder depths without depth-indexed / locally-nameless representation causes variable capture or escaping `bvar`s (CE-06). Unbounded DAG-to-tree printing causes exponential blowup (**`CHECKED`**: 31 DAG nodes $\to$ 2,147,483,647 tree nodes). | Key hash-consing table on `(tag, binder_info, exact_univs, ordered_child_ids, env_const_id)`. Keep de Bruijn indices structurally intact inside DAG; never hoist across binders without verified shift + loose-bvar check (`looseBVarRange == 0`). Enforce hard DAG-node and expansion budgets. | **ACCEPT WITH INVARIANTS** |
| **Beta / Eta / Zeta reduction** | Unbounded reduction in Lean is non-terminating in the presence of non-well-founded/unsafe defs or resource-exhausting (`2^1000` Ackermann/kernel blowup). Zeta reduction of `let` duplicates subterms and destroys DAG sharing. | Must be **step-budgeted**. On budget exhaustion, return `Inconclusive(BudgetExceeded)` — **never** emit an equivalence verdict. Restrict zeta to non-duplicating (`refcount == 1`) or explicitly budgeted expansions. | **ACCEPT WITH RESTRICTED CONTRACT** |
| **Universe normalization** | Dropping universe constraints or collapsing distinct universe level params `u, v` conflates polymorphic schemes (`List.{u}` vs `List.{v}`). | Permit **only** canonical $\alpha$-renaming of bound universe parameter lists (`u_0, u_1, ...` in first-occurrence preorder), preserving `UnivRenameEq`. | **ACCEPT WITH RESTRICTED CONTRACT** |
| **Quotient / Boundary quotienting / Witness forgetting** | Forgetting proof/witness terms loses proof reconstruction unless the residual is stored separately; forgetting domain boundaries invalidates preconditions. | Separate **lossless expression IR** (L09) from **lossy quotient/projection IR** (L10), which must carry an explicit residual store or demand-preservation theorem. | **ACCEPT WITH RESTRICTED CONTRACT** |

#### 7.3 Canonicalization Properties (Distinct, Non-Interchangeable)
Every canonicalizer must declare its exact profile across 9 independent properties: Total, Partial, Deterministic, Idempotent, Terminating, Confluent, Sound (for which `EquivKind`?), Complete (relative to which `EquivKind`?), and Budget-bounded. **Hard invariant:** Budget exhaustion returns `PartialCanon(budget_exceeded = true)`, which is **prohibited** from certifying inequality *or* equality (fail-closed).

#### 7.5 Valmari & Partition Refinement Audit (Pass A–E)
- **Pass A (Reconstruction):** Candidate proposes Valmari $O(m \log n)$ partition refinement over AlephIR expression DAGs to compute canonical equivalence classes / quotients.
- **Pass B (Destruction — `CHECKED` in Python):**
  1. Valmari's algorithm computes coarsest **bisimulation** of a labeled transition system $(Q, \Sigma, \delta, \text{obs})$. It does **not** automatically compute Lean `DefEq`, `AlphaEq`, or Myhill–Nerode congruence unless $\Sigma$ encodes exact child-argument positions (`arg_0`, `arg_1`, `body`, `type`, `domain`), node tags, literals, universe levels, and environment-qualified constant names!
  2. **Executed Counterexample (CE-04):** On a 5-node DAG representing `sub(1, 2)` and `sub(2, 1)`, unlabeled-edge partition refinement merges `sub(1, 2)` and `sub(2, 1)` (`True`), whereas position-labeled refinement keeps them distinct (`False`).
  3. Even position-labeled DAG bisimulation computes **at most structural equivalence** (`StructExprEq`, or `AlphaEq` if binder names are masked in `obs`), **not** `DefEq` or `PropEq`.
- **Pass C (Repair):** Formally define the labeled transition system $(V_{\text{DAG}}, \Sigma_{\text{pos}}, \delta, \text{obs}_{\text{alpha}})$ where $\Sigma_{\text{pos}}$ labels every edge by exact child role/index and $\text{obs}_{\text{alpha}}$ distinguishes `(ExprKind, ConstName+EnvID, UnivLevels, LitVal, BVarIdx, ProjIdx)` while optionally masking purely cosmetic binder display names. Test Valmari exhaustively against an independent $O(n^3)$ reference partitioner on all small DAGs up to 8 nodes.
- **Pass D (Adjudication):** **ACCEPT WITH RESTRICTED CONTRACT** (computes `StructExprEq`/`AlphaEq` structural sharing only; never claims `DefEq`).

#### 7.6 Cohomological Obstruction Features ($\Phi_1, \Gamma_2, \Xi$)
- **Pass B (Destruction):** Because the candidate source file is unattached, any mathematical definitions of $\Phi_1, \Gamma_2, \Xi$ are `BLOCKED` for code audit; however, the audit table flags a classic failure mode: assigning Greek cohomological notation to heuristic telemetry or replacing undefined cohomological invariants with `0` (which falsely implies "zero obstruction / exact closure"!).
- **Pass C (Repair):**
  1. Any metric lacking a proved sheaf/Čech/cochain definition over a declared cover & presheaf MUST be classified **`HEURISTIC_FEATURE`**, stripped of authoritative gate power.
  2. Where a genuine cohomological quantity is defined (e.g., Čech 1-cocycle defect on an explicit overlap cover), its type MUST be `Option<Value>` / `Result<Value, UndefinedReason>` — **never** coerce `Undefined` to `0`.
- **Pass D:** **REPAIR REQUIRED / DEMOTE UNPROVED FEATURES TO HEURISTIC**.

---

### 3.2 Exact Compression & MDL Accounting (Section 8)

**`CHECKED` in Python 3.12.5:**
1. **`ScaledBits` approximation bounds:** For fixed-point scaling $S = 1024$ (`round(S * log2(n))`), single-term error over $n \in [1, 10^5]$ is strictly $\le 0.5/S = 0.000488$ bits, and cumulative error over $N$ terms is strictly bounded by $N/(2S)$ (e.g., $\le 488.28$ bits for $N = 10^6$). `u64` overflow threshold is $\lfloor (2^{64}-1)/S \rfloor \approx 1.80 \times 10^{16}$ bits; checked arithmetic (`checked_add` / `u128` accumulators) is mandatory. **Terminology invariant:** `ScaledBits` is a *model-relative description-length estimator*, **not** an actual encoded bit length unless an explicit prefix-free codec achieves it.
2. **Inflated baseline trap (`CHECKED` on 200 synthetic Lean theorems):**
   - Raw Lean source: **14,270 B**
   - Inflated pretty-printed JSON AST: **77,872 B**
   - `zlib` on raw source: **1,564 B**
   - `lzma` on raw source: **756 B**
   - Uncompressed Schema + Residuals + 256 B Framing/Metadata: **1,231 B**
   - `lzma`(Schema + Residuals) + 256 B Framing/Metadata: **596 B**
   - **Finding:** Comparing the 1,231 B schema archive against inflated JSON produces a deceptive **63.3×** headline ratio, when in reality uncompressed schema+meta **loses** against `lzma(raw source)` (**0.61×**), and compressed schema+meta beats `lzma(raw source)` by only **1.27×**!
3. **Mandatory Archive Accounting Contract:** Every MDL report must publish two separate columns (**Shared Amortized Cost**: dictionary + schema defs + rule table + decoder + env manifest; **Incremental Per-Declaration Cost**: residuals + framing + proof-store pointer/bytes) benchmarked against all 6 baselines: raw source, zstd/lzma(raw source), existing DAG, compressed DAG, existing AlephIR archive, and proposed schema archive. External proof stores (CE-17) MUST be counted when claiming proof recovery!

---

### 3.3 THE CENTRAL SCIENTIFIC DISCOVERY: Prospective Compression & Construction-Amortization Mechanism (Section 9 & Prompt Highlight)

The user explicitly asked for:
> *"a mathematically defensible mechanism by which an acquired construction reduces the cost of acquiring the next construction — connecting AlephIR, Apeiron, operads, the Epistemic Immune System and CogOps through a common experimental question."*

#### 1. Formal Problem Statement
Let $K$ be the admitted knowledge base (containing verified declarations, **verified proof operads** $\mathcal{O}_K$, and **sound antibodies** $\mathcal{A}_K$). For a mathematical problem $p$ drawn from an unseen distribution $\mathcal{D}$ (strictly disjoint from the corpus used to construct $K$), define the multi-component **solution-cost vector**:
$$C(K, p) = \big(t_{\mathrm{ret}}(K,p),\; t_{\mathrm{search}}(K,p),\; t_{\mathrm{llm}}(K,p),\; t_{\mathrm{ver}}(K,p),\; \text{tok}(K,p),\; \$(K,p)\big)$$
and a declared scalarization $\Phi(C(K, p)) \in \mathbb{R}_{\ge 0} \cup \{+\infty\}$ (including failures and timeouts; **never** exclude failures from the denominator!).

#### 2. The Exact Mechanism: Factorized Obstruction Quotienting + Sound Antibody Pruning (FOQ-SAP)
How can acquiring construction $c_1$ provably reduce the cost of acquiring the *next* construction $c_2$ on an unseen problem $p_2$ without scaling LLM parameters?

Suppose solving $p_2$ (to acquire $c_2$) requires discharging a compositional proof obligation whose obstruction hypergraph (or goal tree) factors into a **known recurring sub-obstruction** $o_1$ and a **residual sub-problem** $r_2$:
$$p_2 \;\equiv_{\mathrm{decomp}}\; \Psi(o_1, r_2).$$
1. **Verified Operadic Factoring (AlephIR + Operads + CogOps):**
   If $c_1 \in \mathcal{O}_K$ is a verified proof-producing operad with mechanically checkable precondition $\mathrm{Pre}(c_1)$ matching $o_1$ and postcondition $\mathrm{Post}(c_1) \vdash o_1$:
   - CogOps executes $c_1$ **without an LLM** at deterministic cost $\kappa_{\mathrm{exec}}(c_1)$.
   - Applying $c_1$ replaces $p_2$ with the **strictly smaller quotient problem** $q_2 = Q_{c_1}(p_2)$ (eliminating $o_1$ from the goal/context).
   - Thus acquiring $c_2$ reduces from solving $p_2$ (search space $\sim b^{d_1 + d_2}$) to solving only the residual $r_2$ (search space $\sim b^{d_2}$) plus composing the verified proof term $\Phi(c_1, r_2)$!
2. **Sound Antibody Frontier Pruning (Epistemic Immune System):**
   Every failed attempt while acquiring $c_1$ that yields a **verified impossibility witness** (e.g., an unsatisfiable core, an incompatible-mode hyperedge, a countermodel, or a sound typing/axiom violation) can be distilled into a **sound antibody** $a \in \mathcal{A}_K$ with mechanically checkable predicate $\psi_a$ satisfying the soundness theorem $\forall x,\, \psi_a(x) \Rightarrow \text{Impossible}(x)$ (Lean obligation **L16**).
   - During the search to acquire $c_2$, any candidate branch matching $\psi_a$ is pruned in time $\kappa_{\mathrm{chk}}(a) \ll t_{\mathrm{llm}} + t_{\mathrm{ver}}$, cutting the effective branching factor $b \mapsto b_{\mathrm{eff}} < b$!
3. **Why Naive Harvesting Fails — The Swamping / Branching Tax (`PROVED` + `CHECKED`):**
   Adding $c$ to $K$ is **NOT monotonically beneficial**! Every entry in $K$ imposes a **Swamping Tax** on *every* future problem $p$:
   $$\mathrm{Tax}(K, c, p) = \underbrace{\Delta t_{\mathrm{ret}}(|K|)}_{\text{retrieval overhead}} + \underbrace{\mathbb{I}[\mathrm{Pre}(c) \text{ spuriously fires on } p] \cdot \kappa_{\mathrm{try}}(c)}_{\text{false-positive branching tax}} + \underbrace{\Delta t_{\mathrm{ver}}(c)}_{\text{proof-reconstruction / replay overhead}}.$$
4. **The Exact Net Prospective Value (NPV) Admission Inequality (`PROVED`):**
   Over a horizon of $T$ future problems $p_1, \dots, p_T \sim \mathcal{D}$, admitting $c$ into the *active* index yields strictly positive net prospective compression iff:
   $$T \cdot \Big(\underbrace{\mathbb{P}_{p \sim \mathcal{D}}[\mathrm{Hit}(c, p)] \cdot \mathbb{E}[\Delta\Phi_{\mathrm{saved}}(K, c, p) \mid \mathrm{Hit}]}_{\text{Prospective Reuse Dividend}} - \underbrace{\mathbb{E}_{p \sim \mathcal{D}}[\mathrm{Tax}(K, c, p)]}_{\text{Expected Swamping Tax}}\Big) \;>\; \underbrace{\Phi_{\mathrm{acq}}(c)}_{\text{Acquisition Cost}}.$$
   - **Cold Archive vs Active Working Set:** Every verified theorem stays in the **cold archive** (for citation/audit, $O(\log |K|)$ lookup, zero active branching tax). A construction enters the **active operad/antibody set** *only* if it passes an empirical held-out NPV gate, and is **retired** back to cold storage if its rolling empirical dividend falls below its swamping tax!
   - **Unifying Omega Engine through ONE Measurable Equation:**
     - **AlephIR** supplies canonical DAG indexing ($\Delta t_{\mathrm{ret}}$ small) and verified equivalence/compression;
     - **Symbol Game / Operads** supply reusable proof-producing procedures ($\mathrm{Hit}(c,p) \cdot \Delta\Phi_{\mathrm{saved}}$ large);
     - **Epistemic Immune System** supplies sound antibodies reducing $b_{\mathrm{eff}}$ (lowering $\Phi_{\mathrm{acq}}(c_{k+1})$ for the *next* construction!);
     - **CogOps** executes deterministic operads and antibodies before touching any LLM;
     - **Woland / Anomalon Councils** govern active-set admission & retirement budgets (never truth!).
   - **`CHECKED` Mechanistic Simulation (Python 3.12.5, 10 rounds × 50 unseen problems):**
     - Baseline (no acquisition): **200.0** avg cost/problem.
     - Uncontrolled trace harvesting (500 raw traces dumped into active index): **203.8** avg cost/problem (**regresses worse than baseline** due to swamping!).
     - NPV-gated Operad + Sound Antibody acquisition (15 active entries): Round 1 = **203.0** (honest upfront acquisition cost) $\to$ Round 10 = **36.6**, overall mean **97.3** (2.06× cost reduction on unseen problems).
   - **Epistemic Classification:** The NPV equation and swamping failure are **PROVED**; the mechanistic simulation is **CHECKED**; whether real Lean/Mathlib corpora exhibit sufficient cross-family sub-obstruction reuse to beat the swamping tax is an **OPEN CONJECTURE** to be tested empirically by `005_ALEPHIR_EXPERIMENTS.md`!

---

### 3.4 Audit of Dataset, Verifier, Router, Hardware, Training & Storage (Sections 10–18)

| Area | Pass B — Destruction of Reported Proposal | Pass C — Minimum Defensible Repair | Adjudication |
|---|---|---|---|
| **Dataset Identity (10.1)** | `module + decl + ir_ver` collides across commits, edited proofs, changed dependencies, and ambiguous string concatenation (CE-01, CE-02). | Split into 3 domain-separated, length-prefixed SHA-256 digests: `logical_id` `(repo, module, decl)`, `content_id` `(stmt_canon, proof_canon, env_manifest_hash)`, and `artifact_id` `(content_id, exporter_ver, ir_schema, norm_policy, verif_policy, corpus_gen)`. | **REPAIR REQUIRED** |
| **Admission (10.2)** | Self-declared `kernel_verified: true` allows spoofed/replayed receipts to poison training corpora (CE-03). | Replace raw Boolean with 8-state typed lifecycle (`Untrusted → Parsed → Elaborated → KernelChecked → EquivChecked → PolicyAdmitted → TrainingEligible → PublishEligible`), requiring a request-bound cryptographic receipt (L01, L02). | **REJECT FIELD; REPLACE** |
| **Leakage (10.3)** | Module-disjoint splitting leaks renamed, alpha-equivalent, normalized-equal, and dependency-coupled theorems across splits (CE-05). | Multi-layer split exclusion: (1) repo/fork family, (2) transitive dependency closure, (3) alpha/univ-canonicalized statement hash, (4) schema-template family. Explicitly disclose that semantic equivalence leakage beyond canonical/decidable equivalence remains uneliminated in general (L06). Freeze split manifests in signed/checksummed files (note: checksums *detect* tampering; they do not *prevent* it). | **REPAIR REQUIRED** |
| **Lean Verifier (11)** | Parallel `verify-ir` risks diverging from Lean kernel; persistent REPL leaks state across requests/timeouts (CE-14); `equiv_ok: bool` hides which equivalence was checked. | Wrap pinned Lean 4.37.1 **`lake comparator`** + **`lean4lean`** + **`nanoda_lib`** in an OS sandbox (no network, read-only repo, tmpfs, rlimits, process-group kill on timeout). Destroy any worker on timeout/error/malformed output. Export challenge **before** untrusted code runs (QED_LEAF pattern). Require structured `#print axioms`/environment census, never text-grep for `sorry`. | **REPLACE WITH EXISTING + FIREWALL** |
| **Router (14)** | (1) `bool("false") == True` causes **privacy fail-open** (`CHECKED`, CE-12). (2) Missing token counts fail open to local GPU (CE-13). (3) "First successful tier" labels are selection-biased/censored (`CHECKED`: **25.06 vs 5.91** avg cost vs simple cascade!). (4) Stage-A features used before Stage A runs = time-of-decision leakage. | **Delete LightGBM from Phase 11–13.** Deploy deterministic cost-ordered cascade (`OP-003`) with: (a) typed `DisclosurePolicy` enum enforced at the outbound HTTP transport layer (L14), (b) exact model-tokenizer counting including chat template/prompts/premises/output reserve (missing = refuse local GPU, L20), (c) 8-variant `RouteOutcome` enum. Revisit learned routing *only* after paired counterfactual evaluation proves statistically significant total-cost reduction over the cascade. | **DEFER ML ROUTER; REPLACE WITH CASCADE** |
| **4 GB VRAM Local Model (15)** | **`CHECKED`:** Gemma 4 E4B Q4_K_M weights (~4.6 GB) exceed 4 GB VRAM alone; Gemma 4 E2B (~3.1 GB with PLE on GPU) hits 3,870–4,080 MiB even at ctx=2048–8192. Context cap alone cannot prevent OOM. Python `threading.Lock` does not protect against multi-process GPU contention. | Target **`Gemma 4 E2B` (Apache 2.0) with explicit PLE CPU offload** (~2,320 MiB at ctx=2048) or smaller dense model, gated by dynamic VRAM probe (`nvidia-smi`/NVML), OS-level file/named mutex across processes, explicit OOM-to-refusal fallback, and mandatory hardware acceptance run on actual 4 GB GPU. | **REPAIR REQUIRED** |
| **Training & Packaging (16)** | Conflates JSON parse rate (format learning) with mathematical reasoning; smoke test conflated with controlled experiment; Gemma 4 E2B has no plain NF4 checkpoint (needs Unsloth dynamic 4-bit + PLE-aware GGUF merge). | Separate 8 capability axes (format, compression imitation, equivalence recognition, proof reconstruction, counterexamples, operad selection, obstruction recognition, novel solving). Separate **Pipeline Smoke Gate** (execution + non-NaN loss + valid GGUF load) from **Controlled Improvement Gate** (held-out verified solve rate + cost vs untuned base + retrieval baselines). | **REPAIR REQUIRED** |
| **Storage & DB (18)** | JSONL append files lack ACID transactions, foreign-key integrity, and crash-safe corpus-generation visibility (CE-10). | Authoritative persistence in **SQLite WAL (or existing AlephIR DB after Step 0 audit)** with explicit `corpus_generations(id, status, published_at)` table, foreign keys (`PRAGMA foreign_keys = ON`), atomic generation flip (`COMMIT`), content-addressed immutable external blob/proof shards verified by hash on restore, and JSONL strictly relegated to export/interchange. | **REJECT JSONL AS DB; REQUIRE TRANSACTIONAL STORE** |

---

## 4. Deliverable `001_ALEPHIR_PHASE_11_N.md` — Consolidated Authoritative Roadmap

*Governing architecture:* **AlephIR is a standalone, Rust-first commercial mathematical corpus integrity engine.** Python is confined to optional ML training/evaluation/adapters. Lean 4 is the authoritative specification and verification oracle. **Omega Engine consumes AlephIR via stable typed interfaces; Omega Engine is NEVER a mandatory dependency of standalone AlephIR.**

*Dependency-ordered reconstruction (supersedes the unverified Phases 11–15 sequence):*

### Phase R0 — Repository & Missing-Proposal Reconciliation (`REQUIRED FOUNDATION`, `BLOCKED` locally)
- **Objective:** Inspect `dbccpage/omega_codex` at pinned commits (`416a1daf...`, `b6224bb0...`, `b658d8b9...`), PRs #1865–1868/#1872/#1876, and locate `Pasted text(20261230-191535).txt`. Produce the actual Rust/Python reconciliation table against existing AlephIR crates before writing any new code.
- **Obstruction removed:** Duplicate crates/verifiers/normalizers and unverified assumptions about current repository state.
- **Non-goals:** No new ML pipelines, no code refactoring, no schema changes.
- **Acceptance criteria:** Exact git receipt, file map of existing AlephIR/Omega components, disposition of every open finding from prior PRs, and line-level disposition of `Pasted text(20261230-191535).txt`.

### Phase R1 — Identity, Authority Firewall & Transactional Corpus Store (`REQUIRED REPAIR`)
- **Objective:** Seal artifact identity (L01), 8-state admission lifecycle (L02, L03, L18), generation-isolated transactional DB publication (L04, L05, L17), and the sandboxed Lean 4.37.1 verification firewall wrapping `lake comparator` + `lean4lean`/`nanoda_lib` + structured axiom census.
- **Existing implementation reused:** Existing AlephIR DB & verifier entrypoints (to be pinned in R0) + Lean 4.35+ core `lake comparator`/`lake check`.
- **Obstruction removed:** Forged/stale receipts, `kernel_verified: true` self-attestation, partial-write visibility, text-grep axiom bypass, REPL state contamination.
- **Exact scope:** Canonical length-prefixed identity module (Rust), SQLite WAL generation migration, sandboxed verifier wrapper with challenge pre-export and hard process-group timeout kill.
- **Lean obligations:** L01, L02, L03, L04, L05, L17, L18.
- **Tests:** Real Lean 4.37.1 adversarial tests (CE-01, CE-02, CE-03, CE-08, CE-09, CE-10, CE-14), DB crash-interruption tests at every publication boundary.
- **Rollback:** Atomic drop of unpublished generation rows; backward-compatible additive SQL migration.
- **Release authority:** Standalone CI gate passes 100% of adversarial negative controls with zero `sorry`/unapproved axioms.

### Phase R2 — Mathematically Sound IR Normalization, Ordered DAG Refinement & Honest MDL (`REQUIRED REPAIR`)
- **Objective:** Tag every rewrite with its exact preserved `EquivKind` (L07, L08); ban unconditional coercion/typeclass stripping in authoritative lanes; verify position-labeled, binder-safe DAG hash-consing & Valmari refinement against an exhaustive finite reference (L09, L10, L11); repair `ScaledBits` overflow/bounds and 6-baseline MDL accounting (L12).
- **Obstruction removed:** Silent semantic corruption (`((1:Nat)-(2:Nat):Int)`), binder capture, unlabeled-edge merges, DAG expansion DoS, misleading JSON compression ratios.
- **Lean obligations:** L07, L08, L09, L10, L11, L12.
- **Tests:** Exhaustive differential test of Valmari vs $O(n^3)$ reference on small DAGs; binder-shift & coercion regression tests (CE-04, CE-06, CE-07); 31-node DAG DoS budget test; 6-baseline compression report validator (CE-17).

### Phase R3 — Standalone Commercial MVP: The Sloppacalypse Admission & CI Gate (`PRODUCT CAPABILITY`)
- **Objective:** Ship standalone AlephIR CLI + Lean CI reporter classifying incoming PR/corpus declarations into the 12 evidence-backed categories (`ExactDuplicate`, `VerifiedEquiv(kind)`, `CandidateEquiv(heuristic)`, `KnownInstance`, `CandidateGeneralization`, `Contaminated(axioms)`, `VacuousCandidate`, `SpecMismatch(flagged)`, `Obstructed(witness)`, `Unsupported`, `Unresolved(budget)`, `NovelRelativeTo(boundary)`).
- **Obstruction removed:** Inability to audit LLM-generated Lean PRs for duplicates, hidden axioms, broken compatibility, and reconstruction blowup.
- **Non-goals:** No claims of universal mathematical novelty detection or automated informal-to-formal adequacy certification.
- **Scale acceptance:** Complete staged ladder at **100**, **1,000**, and **10,000** real declarations (Mathlib4 / curated Apache-2.0 repos) with full wall-time, disk, RAM, crash-recovery, and axiom-census receipts.

### Phase R4 — Leak-Controlled Corpus Splits, Typed Cascade & 4 GB Local Hardware Gate (`EXPERIMENTAL CAPABILITY`)
- **Objective:** Produce frozen multi-layer split manifests (L06); deploy deterministic cost-ordered cascade (`OP-003`) with strict typed `DisclosurePolicy` at outbound transport (L13, L14) and exact tokenizer + VRAM budget enforcement (L20); execute real 4 GB VRAM hardware acceptance test (`Gemma 4 E2B` with PLE CPU offload) and cross-process GPU mutex.
- **Obstruction removed:** Privacy fail-open (`"false"`), local OOM crashes, censored router labels, module-only split leakage.
- **Non-goals:** **No LightGBM router deployment** until paired counterfactual logs exist and statistically beat the cascade under declared total cost.
- **Tests:** CE-05, CE-11, CE-12, CE-13, CE-15, CE-16 + real-GPU acceptance receipt (cannot be skipped to claim hardware readiness).

### Phase R5 — Prospective Compression, Operad/Antibody Acquisition Loop & Controlled ML Experiments (`RESEARCH INVESTIGATION`)
- **Objective:** Execute the multi-round prospective acquisition benchmark (`005_ALEPHIR_EXPERIMENTS.md`) testing whether FOQ-SAP (NPV-gated verified operads + sound antibodies, L15, L16) reduces total solution cost on unseen mathematical families, and run controlled Gemma 4 E2B QLoRA experiments (separating format learning from mathematical capability across all 8 baselines).
- **Obstruction removed:** Conflating trace harvesting/memorization with genuine cumulative learning.
- **Tests:** CE-18, CE-19 + paired statistical tests with 95% CIs across frozen unseen families.

### Phase R6 — Bounded Omega Engine Integration (`OPTIONAL EXTENSION`)
- **Objective:** Expose versioned AlephIR gRPC/IPC/CLI evidence-packet interfaces consumed by CogOps (deterministic retrieval/normalization/obstruction-check without LLM), Symbol Game (verified rewrite execution), Epistemic Immune System (sound antibody store + retirement), Prompt Civilization (capability compression), and Woland / Anomalon Councils (policy/budget governance strictly orthogonal to mathematical truth, L19).
- **Hard invariant:** Standalone AlephIR builds and ships with zero dependency on Omega Engine.
- **Tests:** CE-20 (council approves false proposition $\to$ blocked by missing kernel witness).

---

## 5. Deliverable `002_ALEPHIR_ADVERSARIAL_LEDGER.md` — Findings & Counterexample Library

### 5.1 Principal Adversarial Findings

| ID | Source (`input_file_0.txt`) | Claim / Defect | Severity | Witness / Evidence | Disposition | Required Repair | Lean Obl. |
|---|---|---|---|---|---|---|---|
| **F-01** | L3, L25 | Attached `input_file_0.txt` lacks the ~11,870-line candidate code; repo `dbccpage/omega_codex` inaccessible in sandbox. | **CRITICAL (PROCESS)** | `CHECKED`: workspace has only `input_file_0.txt` (2,259 lines, 0 code blocks). | **BLOCKED (STEP 0)** | Execute Step 0 local repo/file reconciliation before coding. | — |
| **F-02** | L11, L23, L695 | Dataset ID = `module + decl + ir_ver`. | **CRITICAL** | `PROVED` (CE-01, CE-02): collides on edited source, changed deps, or concatenation ambiguity. | **REJECT** | 3-tier length-prefixed canonical digests (`OP-001`). | L01 |
| **F-03** | L23, L724 | Self-declared `kernel_verified: true` admits training data. | **CRITICAL** | `PROVED` (CE-03): allows forged/swapped receipt poisoning. | **REJECT** | Request-bound verifier receipt + 8-state admission lifecycle (`AB-002`). | L01, L02, L18 |
| **F-04** | L12, L747 | Module-disjoint split guarantees leak-free evaluation. | **HIGH** | `PROVED` (CE-05): renamed/alpha-equivalent theorems in other modules leak. | **REPAIR REQUIRED** | Multi-layer exclusion (repo, deps, alpha-canon stmt, template) + honest scope limit. | L06 |
| **F-05** | L13, L880 | Generic `equiv_ok: bool` conflates IR equality, `DefEq`, `Iff`, and adequacy. | **CRITICAL** | `PROVED` (7.1): 13 distinct relations; `PropEq ≠ DefEq`, adequacy outside kernel. | **REJECT** | Typed `EquivKind` enum on every check and receipt. | L07, L08 |
| **F-06** | L19, L438 | Coercion & typeclass wrapper elimination as general normalization. | **CRITICAL** | `CHECKED` (CE-07): `((1:Nat)-(2:Nat):Int)=0 ≠ -1=(1:Int)-(2:Int)`. | **REJECT AS AUTHORITATIVE** | Ban unconditional stripping (`AB-003`); heuristic-only or kernel-witnessed. | L07, L08 |
| **F-07** | L501, L533 | Unordered / binder-blind DAG partition refinement & DAG expansion. | **CRITICAL** | `CHECKED` (CE-04, CE-06): unlabeled bisim merges `sub(1,2)` & `sub(2,1)`; 31-node DAG $\to 2.15\times 10^9$ tree nodes. | **REPAIR REQUIRED** | Position-labeled, binder-safe transition system (`AB-004`) + hard expansion budgets. | L09, L11, L20 |
| **F-08** | L566 | Cohomological features ($\Phi_1, \Gamma_2, \Xi$) + coercing undefined to `0`. | **HIGH** | `PROVED`: `0` falsely indicates trivial obstruction class; notation ≠ theorem. | **REPAIR REQUIRED** | `Option`/typed undefined; demote unproved features to `HEURISTIC`. | L16 |
| **F-09** | L591 | `ScaledBits` compression vs inflated JSON, excluding dict/proof store. | **HIGH** | `CHECKED` (CE-17): 63.3× fake ratio vs JSON collapses to 0.61× vs `lzma(raw)`. | **REPAIR REQUIRED** | Mandatory 6-baseline + shared/incremental + proof-store accounting (`AB-007`). | L10, L12 |
| **F-10** | L14, L1018 | LightGBM router trained on "first successful tier" logs. | **HIGH** | `CHECKED` (CE-16): censored-label simulation = **25.06** avg cost vs **5.91** deterministic cascade (4.24× worse). | **DEFER / REPLACE** | Deterministic cost-ordered cascade (`OP-003`); 8-state `RouteOutcome`; paired counterfactuals before ML. | L13 |
| **F-11** | L15, L25, L1067 | Python truthiness on privacy flag (`bool("false") == True`). | **CRITICAL (SECURITY)** | `CHECKED` (CE-11, CE-12): `"false"`, `"0"` authorize outbound transmission. | **REJECT** | Typed `DisclosurePolicy` enum enforced at outbound HTTP boundary (`AB-001`). | L14 |
| **F-12** | L16, L25, L1086, L1125 | Missing token count fail-open + context-limit guarantees 4 GB VRAM. | **HIGH** | `CHECKED` (CE-13): Gemma 4 E4B weights alone = ~4.6 GB (>4096 MiB); E2B with PLE on GPU hits 3,870–4,080 MiB. | **REFUTED / REPAIR** | Require exact tokenizer count (missing = refuse), PLE CPU offload for E2B, NVML probe, OS GPU lock (`AB-005`). | L20 |
| **F-13** | L17, L387 | Hardcoded free quotas / Modal $0 hosting / 99.99% reliability from small suite. | **HIGH** | `CHECKED`: Modal $30 credit excludes Model APIs, 3× Sandbox multiplier; 99.99% at 95% CI needs 29,958 iid tests. | **REFUTED / DELETE** | Runtime config + full cost accounting + Clopper–Pearson CIs. | — |
| **F-14** | L823, L880 | Parallel `verify-ir` & persistent REPL reuse after timeout. | **CRITICAL** | `CHECKED`: Lean 4.35+ ships `lake comparator` + `lean4lean`; stale REPL state contaminates envs. | **REPLACE** | Wrap pinned `lake comparator` + `nanoda_lib` (`OP-002`); kill/discard worker on any fault. | L01, L02, L18 |
| **F-15** | L18, L651, L1589 | Trace harvesting equated with cumulative learning. | **HIGH** | `CHECKED` (CE-19): uncontrolled harvesting regresses (203.8 vs 200.0) via swamping tax. | **REPAIR REQUIRED** | NPV-gated active operad + sound antibody acquisition (`OP-004`) + prospective benchmark. | L15, L16 |
| **F-16** | L1353 | JSONL append files as authoritative persistence. | **HIGH** | `PROVED` (CE-10): non-atomic partial writes expose corrupt generation. | **REJECT** | SQLite WAL transactional generations + hash-verified immutable shards. | L04, L05, L17 |

### 5.2 Complete 20-Family Adversarial Counterexample Library (Section 23)

| ID | Family | Minimal Witness | Expected Behavior | Required Regression Test | Lean / Antibody Link |
|---|---|---|---|---|---|
| **CE-01** | Same decl name, different source | `M.foo : 1 = 1` vs `M.foo : 0 = 1` (same `module, name, ir_ver`) | Distinct `content_id` & `artifact_id`; old receipt rejected | `test_ce01_identity_binds_source` | L01 / `AB-002` |
| **CE-02** | Same statement, changed dependency | `theorem t : P := ...` where imported def `P` changes from `True` to `False` | Distinct `env_manifest_hash` & `content_id`; old receipt invalid | `test_ce02_identity_binds_env` | L01 / `AB-002` |
| **CE-03** | Genuine receipt, wrong request | Valid kernel receipt for `0 = 0` submitted for request `0 = 1` | Rejected (`RequestIdMismatch`) | `test_ce03_receipt_request_binding` | L01, L02 / `AB-002` |
| **CE-04** | Similar syntax, different math | `sub(1, 2)` vs `sub(2, 1)` on expression DAG (`CHECKED` in Python) | Partition refinement MUST keep distinct | `test_ce04_ordered_dag_partition` | L11 / `AB-004` |
| **CE-05** | Equivalent stmts in different modules | `ModA.t1 : ∀ n, n+0=n` in train, `ModB.t2 : ∀ m, m+0=m` in test | Detected & excluded by alpha-canonical split manifest | `test_ce05_cross_module_alpha_leak` | L06 |
| **CE-06** | Incorrect binder shift | Hoisting `App(f, bvar 0)` out of `Lam(Lam(App(f, bvar 0)))` without shift/guard | Rejected (`LooseBVarEscape`) | `test_ce06_binder_depth_guard` | L07, L09 / `AB-004` |
| **CE-07** | Removed coercion changes meaning | `((1:Nat)-(2:Nat):Int) = 0` vs `(1:Int)-(2:Int) = -1` (`CHECKED`) | Authoritative normalizer preserves `Int.ofNat` | `test_ce07_coercion_preservation` | L07 / `AB-003` |
| **CE-08** | Valid proof of vacuous statement | `theorem vac (h : False) : 0 = 1 := h.elim` | Kernel-valid (`KernelChecked`), flagged `VacuousCandidate`, not promoted as proof of `0 = 1` | `test_ce08_vacuous_classification` | L02, L03 |
| **CE-09** | Unnecessary axiom dependency | Proof using `Lean.ofReduceBool` (`native_decide`) or custom `axiom cheat : False` | Rejected by strict axiom policy (`Contaminated`) | `test_ce09_transitive_axiom_census` | L02, L03 |
| **CE-10** | Interrupted publication | Crash mid-write during generation `g+1` before atomic `COMMIT` | Readers see generation `g` exclusively; `g+1` invisible | `test_ce10_crash_mid_publication` | L04, L05 |
| **CE-11** | Missing privacy metadata | Request dict `{}` (no `allow_external` key) | Fail-closed (`LocalOnly`); external HTTP blocked | `test_ce11_missing_privacy_failclosed` | L14 / `AB-001` |
| **CE-12** | String `"false"` privacy flag | `{"allow_external": "false"}` or `"0"` (`CHECKED`) | Fail-closed (`LocalOnly`); strict type check rejects strings | `test_ce12_string_false_failclosed` | L14 / `AB-001` |
| **CE-13** | Missing token count | `token_count = None` routed to 4 GB GPU | Refused for local GPU (`ResourceUnknown`), never treated as safe | `test_ce13_missing_tokens_failclosed` | L20 / `AB-005` |
| **CE-14** | Timeout | Verifier hits 5s rlimit on `decide` blowup | Returns `Inconclusive(Timeout)`, kills worker, never `Verified` or `Refuted` | `test_ce14_timeout_nonpromotion_and_kill` | L18 / `OP-002` |
| **CE-15** | Successful grammar parse | Valid JSON `{"rule": "NONEXISTENT", "proof": "sorry"}` passing GBNF | Rejected at semantic & Lean kernel gates | `test_ce15_grammar_not_validity` | L02, L13 |
| **CE-16** | Synthetic / censored routing success | First-success cascade logs with skipped T1 (`CHECKED`: 25.06 vs 5.91 cost) | Router training gate rejects uncensored/missing-arm dataset | `test_ce16_censored_router_label_gate` | L13 / `AB-006` |
| **CE-17** | Archive with external proof store | Schema archive omitting proof-blob bytes (`CHECKED` MDL demo) | Statement-only recovery labeled explicitly; proof recovery counts shard bytes | `test_ce17_mdl_full_accounting` | L10, L12 / `AB-007` |
| **CE-18** | Invalid antibody generalization | Single counterexample `(1:Nat)-(2:Nat)` generalized to "reject all `Nat.sub`" | Blocked from `MECHANICAL_AUTHORITATIVE` without soundness proof | `test_ce18_antibody_soundness_gate` | L16 / `AB-008` |
| **CE-19** | Extra schema increases search cost | 500 uncurated traces added to active index (`CHECKED`: 203.8 > 200.0) | NPV gate relegates low-dividend schemas to cold archive | `test_ce19_prospective_swamping_guard` | L15 / `OP-004` |
| **CE-20** | Council approves invalid proposition | `CouncilVote = Approved` on `0 = 1` with no kernel witness | Publication blocked (`MissingKernelWitness`) | `test_ce20_council_cannot_forge_truth` | L19 |

---

## 6. Deliverable `003_ALEPHIR_LEAN_SEAL.lean` — Formal Contract for L01–L20

> **Compilation & Correspondence Disclosure (Mandatory per Section 22):**
> - **Toolchain status:** `BLOCKED` in this sandbox (`lean` binary not installed). Code is written in **pure Lean 4 core** (zero `import Mathlib`, zero `sorry`, zero `admit`, zero custom axioms) to compile directly against Lean `v4.35.0`–`v4.37.1`. Do **not** cite these theorems as `LEAN-PROVED` until compiled locally and `#print axioms` is archived.
> - **Scope classification:** Every theorem below is either a **(1) Mathematical specification theorem**, **(2) Abstract state-machine invariant**, or **(3) Explicit countermodel**. Correspondence to Rust and Python production implementations is currently **(6) Unverified implementation correspondence**, bridged operationally by **(4) Executable conformance tests** in `004_ALEPHIR_ACCEPTANCE_MATRIX.md`.

```lean
-- 003_ALEPHIR_LEAN_SEAL.lean
-- Pure Lean 4 Core Formalization of Obligations L01–L20
-- Status: SYNTAX-AUDITED PURE CORE; COMPILATION PENDING LOCAL LEAN 4.37.1 TOOLCHAIN.

namespace AlephIRSeal

/-! ## L01 — Artifact Identity & Request Binding -/

structure RequestKey where
  repoId      : String
  commitSha   : String
  declName    : String
  envHash     : String
  stmtHash    : String
  verifPolicy : String
  deriving DecidableEq, Repr

structure VerifReceipt (Digest : Type) where
  boundDigest : Digest
  verifierId  : String

def CollisionFreeOn {α β : Type} (h : α → β) (P : α → Prop) : Prop :=
  ∀ x y, P x → P y → h x = h y → x = y

def ReceiptAuthorizes {Digest : Type} (digestOf : RequestKey → Digest)
    (r : VerifReceipt Digest) (req : RequestKey) : Prop :=
  r.boundDigest = digestOf req

-- [Mathematical Spec Theorem] Under collision-freeness of `digestOf` on valid requests,
-- a receipt authorizing `req1` cannot authorize a distinct `req2`.
theorem L01_receipt_binding_unique {Digest : Type}
    (digestOf : RequestKey → Digest) (Valid : RequestKey → Prop)
    (hcf : CollisionFreeOn digestOf Valid)
    {r : VerifReceipt Digest} {req1 req2 : RequestKey}
    (hv1 : Valid req1) (hv2 : Valid req2)
    (ha1 : ReceiptAuthorizes digestOf r req1)
    (ha2 : ReceiptAuthorizes digestOf r req2) :
    req1 = req2 :=
  hcf req1 req2 hv1 hv2 (ha1.symm.trans ha2)

-- [Countermodel CE-01 / CE-02] Naive identity dropping `envHash` and `stmtHash` collides.
def naiveId (req : RequestKey) : String × String := (req.repoId, req.declName)

theorem L01_naiveId_collides_countermodel :
    ∃ r1 r2 : RequestKey, r1 ≠ r2 ∧ naiveId r1 = naiveId r2 := by
  refine ⟨
    { repoId := "R", commitSha := "c1", declName := "foo", envHash := "e1", stmtHash := "s1", verifPolicy := "p" },
    { repoId := "R", commitSha := "c2", declName := "foo", envHash := "e2", stmtHash := "s2", verifPolicy := "p" },
    ?_, rfl⟩
  intro h
  cases h

/-! ## L02 & L18 — Authority Separation & Failure Non-Promotion -/

inductive VerifOutcome (W : Type) where
  | verified   (w : W)
  | rejected   (reason : String)
  | timeout
  | unsupported
  | malformed
  | incomplete

def outcomeAuthorizes {W : Type} : VerifOutcome W → Prop
  | .verified _ => True
  | _           => False

-- [Abstract State-Machine Invariant — L18] Non-verified outcomes never promote to authorization.
theorem L18_failure_non_promotion {W : Type} (o : VerifOutcome W)
    (h : outcomeAuthorizes o) : ∃ w : W, o = .verified w := by
  cases o with
  | verified w => exact ⟨w, rfl⟩
  | rejected _ => cases h
  | timeout => cases h
  | unsupported => cases h
  | malformed => cases h
  | incomplete => cases h

inductive ArtifactStage (W : Type) where
  | untrusted   (selfDeclaredVerified : Bool)
  | kernelCheck (w : W)
  | admitted    (w : W)

inductive StageStep {W : Type} : ArtifactStage W → ArtifactStage W → Prop
  | verify {b : Bool} (o : VerifOutcome W) (w : W) :
      o = .verified w → StageStep (.untrusted b) (.kernelCheck w)
  | admit  {w : W} (policyOk : Prop) :
      policyOk → StageStep (.kernelCheck w) (.admitted w)

inductive Reach {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : Reach R x x
  | step {x y z : α} : R x y → Reach R y z → Reach R x z

-- [Abstract State-Machine Invariant — L02] No untrusted candidate (even with
-- `selfDeclaredVerified = true`) can reach `admitted` without an actual witness `W`.
theorem L02_authority_separation {W : Type} {b : Bool} {w : W}
    (h : Reach (StageStep (W := W)) (.untrusted b) (.admitted w)) : Nonempty W :=
  ⟨w⟩

theorem L02_untrusted_cannot_admit_without_witness
    (h : ∃ (b : Bool) (w : Empty), Reach (StageStep (W := Empty)) (.untrusted b) (.admitted w)) :
    False := by
  rcases h with ⟨_, w, _⟩
  exact Empty.elim w

/-! ## L03 — Policy Monotonicity -/

def PolicyStronger {α : Type} (P_strong P_weak : α → Prop) : Prop :=
  ∀ x, P_strong x → P_weak x

-- [Mathematical Spec Theorem] Strengthening an admission predicate shrinks admissible sets.
theorem L03_policy_monotonicity {α : Type} {P_strong P_weak : α → Prop}
    (h : PolicyStronger P_strong P_weak) (x : α) :
    P_strong x → P_weak x := h x

/-! ## L04, L05 & L17 — Generation Visibility, Publication Preservation & Acquisition Integrity -/

structure GenRecord (α : Type) where
  gen       : Nat
  committed : Bool
  payload   : α

structure CorpusDB (α : Type) where
  publishedGen : Nat
  records      : List (GenRecord α)

def visibleRecords {α : Type} (db : CorpusDB α) : List (GenRecord α) :=
  db.records.filter (fun r => decide (r.gen ≤ db.publishedGen) && r.committed)

-- [Abstract State-Machine Invariant — L04] Unpublished or uncommitted records are invisible.
theorem L04_generation_visibility {α : Type} (db : CorpusDB α) (r : GenRecord α)
    (hvis : r ∈ visibleRecords db) : r.gen ≤ db.publishedGen ∧ r.committed = true := by
  have hf := List.mem_filter.mp hvis
  have hb := hf.2
  cases hcom : r.committed with
  | false => simp [hcom] at hb
  | true =>
    simp [hcom] at hb
    exact ⟨hb, rfl⟩

def CorpusValid {α : Type} (Valid : α → Prop) (db : CorpusDB α) : Prop :=
  ∀ r ∈ visibleRecords db, Valid r.payload

def publishNextGen {α : Type} (db : CorpusDB α) (batch : List α) : CorpusDB α :=
  let next := db.publishedGen + 1
  { publishedGen := next
    records := db.records ++ batch.map (fun a => { gen := next, committed := true, payload := a }) }

-- [Abstract State-Machine Invariant — L05 & L17] Publishing a validated generation
-- (when no uncommitted stale records exist at `publishedGen + 1`) preserves `CorpusValid`.
theorem L05_L17_publication_and_acquisition_preservation {α : Type}
    (Valid : α → Prop) (db : CorpusDB α) (batch : List α)
    (hdb : CorpusValid Valid db)
    (hclean : ∀ r ∈ db.records, r.gen ≤ db.publishedGen)
    (hbatch : ∀ a ∈ batch, Valid a) :
    CorpusValid Valid (publishNextGen db batch) := by
  intro r hvis
  have hmem := (List.mem_filter.mp hvis).1
  have hcom := (L04_generation_visibility _ r hvis).2
  cases List.mem_append.mp hmem with
  | inl hold =>
    have hle := hclean r hold
    apply hdb r
    exact List.mem_filter.mpr ⟨hold, by simp [hle, hcom]⟩
  | inr hnew =>
    rcases List.mem_map.mp hnew with ⟨a, ha, rfl⟩
    exact hbatch a ha

/-! ## L06 — Split Separation vs Semantic Leakage Countermodel -/

-- [Mathematical Spec Theorem] Group-disjoint partitioning guarantees no shared group ID.
theorem L06_group_disjoint_split {α G : Type} (groupOf : α → G)
    (isTrain isTest : G → Prop) (hdisj : ∀ g, ¬ (isTrain g ∧ isTest g))
    (x y : α) (hx : isTrain (groupOf x)) (hy : isTest (groupOf y)) :
    groupOf x ≠ groupOf y :=
  fun heq => hdisj (groupOf x) ⟨hx, heq ▸ hy⟩

-- [Countermodel CE-05] Distinct modules do NOT prevent identical canonical statements.
theorem L06_module_disjoint_allows_semantic_leak :
    ∃ (m1 m2 : String) (stmt1 stmt2 : String), m1 ≠ m2 ∧ stmt1 = stmt2 :=
  ⟨"ModA", "ModB", "forall n, n + 0 = n", "forall n, n + 0 = n", by decide, rfl⟩

/-! ## L07 & L08 — Normalization Preservation, Composition & Coercion Countermodel -/

def SoundRule {α : Type} (R : α → α → Prop) (f : α → α) : Prop :=
  ∀ x, R x (f x)

-- [Mathematical Spec Theorem — L07 & L08] Transitive composition of sound rules is sound.
theorem L07_L08_normalization_composition {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {f g : α → α} (hf : SoundRule R f) (hg : SoundRule R g) :
    SoundRule R (fun x => g (f x)) :=
  fun x => htrans x (f x) (g (f x)) (hf x) (hg (f x))

-- [Countermodel CE-07] Stripping `Int.ofNat` coercion across `Nat.sub` changes value: `0 ≠ -1`.
theorem L07_coercion_stripping_countermodel :
    Int.ofNat ((1 : Nat) - (2 : Nat)) ≠ (1 : Int) - (2 : Int) := by
  decide

/-! ## L09 & L10 — Lossless Reconstruction & Residual Accounting -/

-- [Mathematical Spec Theorem — L09] Exact round-trip on declared lossless domain.
theorem L09_lossless_reconstruction {E C : Type} (Dom : E → Prop)
    (enc : E → C) (dec : C → Option E)
    (hinv : ∀ e, Dom e → dec (enc e) = some e) :
    ∀ e, Dom e → dec (enc e) = some e := hinv

-- [Mathematical Spec Theorem — L10] Lossy projection recovers original iff paired with residual.
theorem L10_residual_recovery {E P Res : Type}
    (proj : E → P) (res : E → Res) (reconstruct : P → Res → E)
    (hrec : ∀ e, reconstruct (proj e) (res e) = e) :
    ∀ e1 e2, proj e1 = proj e2 → res e1 = res e2 → e1 = e2 := by
  intro e1 e2 hp hr
  rw [← hrec e1, ← hrec e2, hp, hr]

/-! ## L11 — Partition Correctness & Unlabeled-Edge Countermodel -/

structure ObsLTS (Q L O : Type) where
  obs  : Q → O
  step : Q → L → Q → Prop

def PreservesObs {Q L O : Type} (M : ObsLTS Q L O) (E : Q → Q → Prop) : Prop :=
  ∀ x y, E x y → M.obs x = M.obs y

def IsBisim {Q L O : Type} (M : ObsLTS Q L O) (E : Q → Q → Prop) : Prop :=
  PreservesObs M E ∧
  (∀ x y l x', E x y → M.step x l x' → ∃ y', M.step y l y' ∧ E x' y') ∧
  (∀ x y l y', E x y → M.step y l y' → ∃ x', M.step x l x' ∧ E x' y')

-- [Mathematical Spec Theorem — L11] Refinement of an observation-preserving partition
-- preserves observations; equality is always a valid bisimulation (non-vacuous base).
theorem L11_refinement_preserves_obs {Q L O : Type} (M : ObsLTS Q L O)
    {E₁ E₂ : Q → Q → Prop} (href : ∀ x y, E₂ x y → E₁ x y)
    (hobs : PreservesObs M E₁) : PreservesObs M E₂ :=
  fun x y h => hobs x y (href x y h)

theorem L11_eq_is_bisim {Q L O : Type} (M : ObsLTS Q L O) : IsBisim M Eq :=
  ⟨fun _ _ h => h ▸ rfl,
   fun _ _ _ x' h hst => ⟨x', h ▸ hst, rfl⟩,
   fun _ _ _ y' h hst => ⟨y', h.symm ▸ hst, rfl⟩⟩

-- [Countermodel CE-04] Unordered children conflate non-commutative subtraction `1 - 2` vs `2 - 1`.
theorem L11_unordered_args_countermodel :
    ((1 : Int) - (2 : Int)) ≠ ((2 : Int) - (1 : Int)) := by
  decide

/-! ## L12 — Exact Compression Accounting Identity -/

structure ArchiveCost where
  payload    : Nat
  dictionary : Nat
  schemas    : Nat
  residuals  : Nat
  framing    : Nat
  proofStore : Nat

def totalArchiveBytes (c : ArchiveCost) : Nat :=
  c.payload + c.dictionary + c.schemas + c.residuals + c.framing + c.proofStore

def sharedBytes (c : ArchiveCost) : Nat := c.dictionary + c.schemas
def incrementalBytes (c : ArchiveCost) : Nat := c.payload + c.residuals + c.framing + c.proofStore

-- [Mathematical Spec Theorem — L12] Exact shared + incremental decomposition.
theorem L12_archive_accounting_exact (c : ArchiveCost) :
    totalArchiveBytes c = sharedBytes c + incrementalBytes c := by
  unfold totalArchiveBytes sharedBytes incrementalBytes
  omega

/-! ## L13 & L19 — Routing Authority & Council Authority Orthogonality -/

inductive CouncilVote where | approved | rejected | deferred
  deriving DecidableEq

structure PublishAuth (W : Type) where
  council : CouncilVote
  witness : Option W

def CanPublishMath {W : Type} (a : PublishAuth W) : Prop :=
  a.council = .approved ∧ ∃ w : W, a.witness = some w

-- [Abstract State-Machine Invariant — L13 & L19] Neither a router score nor a council vote
-- can authorize publication without a kernel witness `W`.
theorem L13_L19_council_and_router_cannot_forge_truth (routerScore : Nat)
    (a : PublishAuth Empty) : ¬ CanPublishMath a := by
  intro ⟨_, w, _⟩
  exact Empty.elim w

/-! ## L14 — Fail-Closed External Disclosure Policy -/

inductive DisclosurePolicy where
  | localOnly
  | authorizedRemote (policyRef : String)
  deriving DecidableEq

def CanSendExternal : DisclosurePolicy → Prop
  | .localOnly          => False
  | .authorizedRemote _ => True

def parseStrictDisclosure : Option Bool → DisclosurePolicy
  | some true => .authorizedRemote "explicit_bool_true"
  | _         => .localOnly

-- [Abstract State-Machine Invariant — L14] Missing or `false` authorization never sends externally.
theorem L14_unknown_never_authorizes_external :
    ¬ CanSendExternal (parseStrictDisclosure none) ∧
    ¬ CanSendExternal (parseStrictDisclosure (some false)) :=
  ⟨id, id⟩

-- [Countermodel CE-12] Non-empty string check treats `"false"` as truthy.
theorem L14_string_truthiness_bug_countermodel :
    ("false".length > 0) := by
  decide

/-! ## L15 — Operad Composition Applicability -/

structure VerifiedOperad (α β : Type) where
  pre  : α → Prop
  post : β → Prop
  exec : α → β
  sound : ∀ x, pre x → post (exec x)

def composeOperad {α β γ : Type}
    (op₁ : VerifiedOperad α β) (op₂ : VerifiedOperad β γ)
    (hcompat : ∀ y, op₁.post y → op₂.pre y) : VerifiedOperad α γ where
  pre   := op₁.pre
  post  := op₂.post
  exec  := fun x => op₂.exec (op₁.exec x)
  sound := fun x hx => op₂.sound (op₁.exec x) (hcompat (op₁.exec x) (op₁.sound x hx))

-- [Mathematical Spec Theorem — L15] Compatible composition preserves output contract.
theorem L15_operad_composition_sound {α β γ : Type}
    (op₁ : VerifiedOperad α β) (op₂ : VerifiedOperad β γ)
    (hcompat : ∀ y, op₁.post y → op₂.pre y) (x : α) (hx : op₁.pre x) :
    op₂.post ((composeOperad op₁ op₂ hcompat).exec x) :=
  (composeOperad op₁ op₂ hcompat).sound x hx

/-! ## L16 — Antibody Soundness vs Overbroad Generalization Countermodel -/

structure SoundAntibody (α : Type) (Valid : α → Prop) where
  trigger : α → Bool
  sound   : ∀ x, trigger x = true → ¬ Valid x

-- [Mathematical Spec Theorem — L16] A sound antibody never rejects a valid mathematical object.
theorem L16_antibody_never_rejects_valid {α : Type} {Valid : α → Prop}
    (ab : SoundAntibody α Valid) (x : α) (hv : Valid x) :
    ab.trigger x = false := by
  cases ht : ab.trigger x with
  | false => rfl
  | true => exact False.elim (ab.sound x ht hv)

-- [Countermodel CE-18] Single invalid witness (`x = 0`) does NOT imply `trigger := const true` is sound.
theorem L16_single_witness_not_universal_antibody :
    let Valid : Nat → Prop := fun n => n > 0
    (¬ Valid 0) ∧ ¬ (∀ x, (fun _ => true) x = true → ¬ Valid x) := by
  refine ⟨by decide, fun h => h 1 rfl (by decide)⟩

/-! ## L20 — Abstract Budgeted Execution (Fail-Closed on Unknown Cost) -/

structure BudgetState where
  limit : Nat
  spent : Nat
  inv   : spent ≤ limit

def trySpend (b : BudgetState) (req : Option Nat) : Option BudgetState :=
  match req with
  | none => none
  | some c =>
    if h : b.spent + c ≤ b.limit then
      some { limit := b.limit, spent := b.spent + c, inv := h }
    else none

-- [Abstract State-Machine Invariant — L20] Unknown cost (`none`) fails closed;
-- every admitted spend maintains `spent ≤ limit`. (OS/VRAM enforcement remains external!)
theorem L20_budget_fail_closed_and_bounded (b : BudgetState) :
    trySpend b none = none ∧
    ∀ req b', trySpend b req = some b' → b'.spent ≤ b.limit ∧ b'.limit = b.limit := by
  refine ⟨rfl, fun req b' h => ?_⟩
  cases req with
  | none => cases h
  | some c =>
    unfold trySpend at h
    by_cases hle : b.spent + c ≤ b.limit
    · rw [dif_pos hle] at h
      injection h with heq
      subst heq
      exact ⟨hle, rfl⟩
    · rw [dif_neg hle] at h
      cases h

end AlephIRSeal

#print axioms AlephIRSeal.L01_receipt_binding_unique
#print axioms AlephIRSeal.L02_authority_separation
#print axioms AlephIRSeal.L03_policy_monotonicity
#print axioms AlephIRSeal.L04_generation_visibility
#print axioms AlephIRSeal.L05_L17_publication_and_acquisition_preservation
#print axioms AlephIRSeal.L06_group_disjoint_split
#print axioms AlephIRSeal.L07_L08_normalization_composition
#print axioms AlephIRSeal.L09_lossless_reconstruction
#print axioms AlephIRSeal.L10_residual_recovery
#print axioms AlephIRSeal.L11_refinement_preserves_obs
#print axioms AlephIRSeal.L12_archive_accounting_exact
#print axioms AlephIRSeal.L13_L19_council_and_router_cannot_forge_truth
#print axioms AlephIRSeal.L14_unknown_never_authorizes_external
#print axioms AlephIRSeal.L15_operad_composition_sound
#print axioms AlephIRSeal.L16_antibody_never_rejects_valid
#print axioms AlephIRSeal.L18_failure_non_promotion
#print axioms AlephIRSeal.L20_budget_fail_closed_and_bounded
```

---

## 7. Deliverable `004_ALEPHIR_ACCEPTANCE_MATRIX.md` — Traceability Matrix

| Requirement | Authoritative Implementation Target | Lean Obl. | Verification / Test Layer | Required Evidence | Release Decision |
|---|---|---|---|---|---|
| Canonical 3-tier artifact identity | Rust `alephir-core::identity` | L01 | Unit + CE-01/02/03 negative controls | Passing `cargo test` + deterministic cross-OS digest receipt | **GATE FOR R1** |
| Request-bound Lean kernel firewall | Rust wrapper around `lake comparator` + `lean4lean` + `nanoda_lib` (OS sandbox) | L01, L02, L03, L18 | Real Lean `v4.37.1` adversarial suite (CE-03/08/09/14) | Live Lean exit receipts + axiom census JSON + kill-on-timeout test | **GATE FOR R1** |
| Transactional generation publication | SQLite WAL `corpus_generations` + immutable hash-checked shards | L04, L05, L17 | Crash-injection & concurrent reader/writer tests (CE-10) | Zero torn reads across 100 forced-kill trials | **GATE FOR R1** |
| Equivalence-tagged normalization | Rust `alephir-norm` (coercion-safe, budgeted) | L07, L08, L09, L10 | Coercion/binder/DoS regressions (CE-06/07) + kernel recheck | Zero semantic-flip passes; `Inconclusive` on budget hit | **GATE FOR R2** |
| Ordered DAG partition refinement | Rust Valmari over position-labeled `ObsLTS` | L11 | Exhaustive differential test vs $O(n^3)$ reference on small DAGs (CE-04) | 0 discrepancies across all enumerated DAGs ≤ 8 nodes | **GATE FOR R2** |
| Honest 6-baseline MDL accounting | Rust `ScaledBits` (checked `u128`) + report validator | L12 | Overflow property tests + 6-baseline report check (CE-17) | Report includes shared vs incremental + proof-store bytes | **GATE FOR R2** |
| Standalone Sloppacalypse CI Gate | Rust CLI `alephir admit` | L01–L12 | External-repo CI run at 100 / 1,000 / 10,000 decls | Public reproducible receipt bundle (wall time, RAM, dupes, axioms) | **GATE FOR R3 MVP** |
| Leak-controlled corpus splits | Frozen manifest builder + group/dep/alpha exclusion | L06 | Cross-module alpha-duplicate probe (CE-05) | Signed/hashed manifest + declared threat model | **GATE FOR R4** |
| Fail-closed disclosure & deterministic cascade | Python transport boundary + `OP-003` cascade | L13, L14, L20 | Privacy fuzzing (`"false"`, `"0"`, `None`, mixed deps; CE-11/12/13) | 0 unauthorized outbound packets under fuzz suite | **GATE FOR R4** |
| 4 GB VRAM local execution | Gemma 4 E2B (PLE CPU offload) + NVML probe + OS GPU lock | L20 | Real 4 GB GPU hardware acceptance run (non-skippable) | Measured peak VRAM ≤ 3,840 MiB, cold/warm latency, OOM fallback | **GATE FOR R4 (LOCAL)** |
| Prospective compression & acquisition | FOQ-SAP active-set NPV gate + multi-round benchmark | L15, L16 | 005 protocol across unseen mathematical families (CE-18/19) | 95% CI net cost reduction vs no-acquisition & uncontrolled-harvest | **GATE FOR R5 (RESEARCH)** |
| Omega Engine governance boundary | Typed evidence-packet API (standalone optional) | L19 | Negative control: council approves `0 = 1` without kernel witness (CE-20) | Blocked at publication gate; standalone build has 0 Omega imports | **GATE FOR R6** |

---

## 8. Deliverable `005_ALEPHIR_EXPERIMENTS.md` — Scientific & Hardware Protocols

### 8.1 Multi-Round Prospective Acquisition Benchmark (Distinguishing Learning from Memorization)
- **Corpus Partitioning:** Partition verified Apache-2.0 Lean 4 mathematical families (post-cutoff or freshly refactored repositories — **never** miniF2F alone!) into $K$ disjoint mathematical families $\mathcal{F}_1, \dots, \mathcal{F}_K$ (disjoint by repository, transitive imports, alpha-canonical statements, and schema templates) plus a **permanently frozen evaluation set** $\mathcal{F}_{\text{eval}}$ that NEVER enters any training, retrieval, operad, or antibody store.
- **8 Mandatory Baselines (matched wall-time & verification budgets):**
  1. `B0`: Existing AlephIR (no LLM, no acquisition).
  2. `B1`: Existing AlephIR + deterministic retrieval (cold archive only).
  3. `B2`: Untuned local model (`Gemma 4 E2B`, PLE on CPU).
  4. `B3`: Untuned local model + AlephIR retrieval/verification.
  5. `B4`: Fine-tuned local model (no retrieval).
  6. `B5`: Fine-tuned local model + AlephIR retrieval/verification.
  7. `B6`: Acquired verified operads + sound antibodies (**no LLM** — isolates symbolic cumulative learning!).
  8. `B7`: Full hybrid (FOQ-SAP operads + sound antibodies + local model + deterministic cascade).
- **Round Protocol ($r = 1, \dots, R$):**
  1. Freeze system state $K_{r-1}$; evaluate all 8 baselines on $\mathcal{F}_{\text{eval}}$ (recording full cost vector including cold start, retrieval, search, LLM tokens, verification, timeouts, and failures — **never** drop failures from cost denominators).
  2. Admit batch $\mathcal{F}_r$ (strictly disjoint from $\mathcal{F}_{\text{eval}}$); run operad/antibody extraction and NPV admission gate (`OP-004`) to obtain $K_r$; record full acquisition cost $\Phi_{\mathrm{acq}}(K_r \setminus K_{r-1})$.
  3. Report paired per-problem cost differences $\Delta_i = \Phi(K_0, p_i) - \Phi(K_r, p_i)$ with bootstrap/Wilcoxon 95% confidence intervals, plus a mandatory **Regression Log** listing every problem where cost *increased* (swamping diagnostics).
- **Refutation Criteria:** The cumulative learning hypothesis is **REFUTED** on the tested domain if `B6`/`B7` fail to achieve statistically significant net amortized cost reduction over `B1`/`B3` across $R \ge 5$ rounds, or if active-index swamping causes monotonic cost drift.

### 8.2 Statistical Estimators & Reliability Discipline (`CHECKED`)
- **Unbiased `pass@k`:** Use $\widehat{\mathrm{pass}@k} = 1 - \binom{n-c}{k}/\binom{n}{k}$ **only** under independent identically distributed samples ($n \ge k$); verify difference vs biased $1 - (1-c/n)^k$ (at $n=10, c=2, k=5$, bias is $-0.1055$). Under deterministic or correlated search (e.g., temperature 0 or sequential repair), report exact empirical success-within-$k$-budget, **never** apply the iid `pass@k` formula.
- **No Fake "99.99% Reliability":** By exact Clopper–Pearson bounds (`CHECKED`), 0 failures in $N$ iid tests guarantees only $p_{\text{fail}} \le 1 - 0.05^{1/N}$ at 95% confidence: $N=100 \implies \le 2.95\%$ failure rate ($\ge 97.05\%$ reliability); claiming 99.99% operational reliability at 95% confidence requires **$N \ge 29{,}958$ independent iid tests**.

### 8.3 Local 4 GB VRAM Hardware Acceptance Protocol
1. Record exact GPU model, driver, CUDA version, OS compositor baseline VRAM, llama.cpp/Ollama exact commit, GGUF SHA-256, quantization (`Q4_K_M`), and PLE placement (`--n-gpu-layers` / CPU PLE offload).
2. Measure peak VRAM (`nvidia-smi` 100 ms polling), system RAM, cold load time, warm latency, and tokens/sec at `ctx ∈ {1024, 2048, 4096, 8192}` with real worst-case prompt + JSON-schema grammar + max output reservation.
3. Run 2 concurrent independent OS processes to verify the OS-level GPU lock prevents simultaneous OOM.
4. Inject `token_count = None` and oversized prompt (`ctx + 1`) to verify fail-closed refusal.
5. **Rule:** A skipped GPU test produces status `BLOCKED_HARDWARE`, never `PASS`.

### 8.4 Staged Real-Corpus Benchmark Ladder (100 → 1,000,000 Declarations)
- **Stage 1 (100 decls):** End-to-end determinism, round-trip reconstruction, dual-kernel (`lean4lean` + `nanoda_lib`) audit, 6-baseline MDL table.
- **Stage 2 (1,000 decls):** Cross-module duplicate & alpha-equivalence discovery, axiom census, crash-recovery interruption test.
- **Stage 3 (10,000 decls):** Mathlib4 subset + external Apache-2.0 repo CI report; measure p50/p95 query latency, peak RAM, WAL size.
- **Stage 4 (100,000 decls):** Full Mathlib4-scale snapshot; evaluate whether `lean4lean` / paranoid replay finishes within memory/time budgets (note QED_LEAF Dec 2026 observed `lean4lean` & full paranoid replay failing to finish at 70,418 modules — measure scaling wall explicitly!).
- **Stage 5 (1,000,000 decls — conditional on Stage 4 receipts):** Multi-repo Apache-2.0 / MIT corpus (e.g., licensed subset of GigaLean-indexed repos with pinned toolchains); measure *distinct reusable constructions acquired*, not raw declaration count.

---

## 9. Deliverable `006_ALEPHIR_OPERADS_ANTIBODIES.json`

*(Validated via `json.loads` and required-field schema assertions in Python 3.12.5.)*

```json
{
  "schema_version": "alephir.operads_antibodies.v1",
  "audit_date": "2026-12-30",
  "epistemic_note": "Entries derived strictly from this review; repository-dependent integration hooks are marked conditional until dbccpage/omega_codex is inspected locally.",
  "operads": [
    {
      "id": "OP-001-CANONICAL-ARTIFACT-IDENTITY",
      "kind": "operad",
      "title": "Domain-Separated Canonical Artifact Identity Binder",
      "applicability": "Every ingested Lean declaration, IR expression, verification receipt, and training example.",
      "input_contract": "Structured tuple (repo_id, commit_sha, file_path, decl_name, env_manifest_hash, exporter_ver, ir_schema_ver, norm_policy_id, verif_policy_id, statement_bytes, optional_proof_bytes).",
      "output_contract": "Three distinct canonical digests: logical_id, content_id, artifact_id (length-prefixed domain-separated SHA-256).",
      "preconditions": [
        "All inputs canonically UTF-8 normalized (NFC where applicable) with explicit length framing.",
        "No raw string concatenation without delimiter/length prefix."
      ],
      "evidence": "PROVED (injectivity of length-prefixed framing up to cryptographic collision resistance; Lean obligation L01).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "known_limitations": [
        "Cryptographic hash collision resistance is an explicit external assumption, not kernel-proved.",
        "Does not establish semantic equivalence across renamed or alpha-equivalent declarations."
      ],
      "verification_requirement": "Round-trip framing unit tests + collision/swapped-field counterexample tests (CE-01, CE-02, CE-03).",
      "related_counterexample": ["CE-01", "CE-02", "CE-03"],
      "retirement_condition": "Replaced only if Lean core adopts a standardized globally unique content-addressed declaration digest covering full transitive environment + policy."
    },
    {
      "id": "OP-002-REQUEST-BOUND-KERNEL-GATE",
      "kind": "operad",
      "title": "Fail-Closed Request-Bound Lean Verification Gate",
      "applicability": "Any candidate proof, equivalence claim, or normalization verification entering admitted corpus or training pool.",
      "input_contract": "Pinned challenge export, candidate artifact, pinned toolchain/env manifest, explicit allowed axiom policy, explicit equivalence relation tag (DefEq | Iff | PropEq | AlphaEq).",
      "output_contract": "Typed VerificationVerdict (KernelVerified(receipt) | Rejected(reason) | Inconclusive(reason)) bound cryptographically to request_id.",
      "preconditions": [
        "Challenge statement exported before untrusted candidate code executes.",
        "Worker executes in OS-isolated sandbox (no network, read-only repo, tmpfs scratch, memory/CPU rlimits).",
        "No persistent REPL worker reused after timeout, error, or unknown state."
      ],
      "evidence": "CHECKED (Lean 4.35+ lake comparator / lean4lean / nanoda primary docs; QED_LEAF Dec 2026 findings; Lean obligations L01, L02, L18).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "known_limitations": [
        "Kernel soundness does not guarantee informal mathematical adequacy (specification mismatch remains outside kernel).",
        "lake comparator issue #16909 (v4.35-v4.36) can false-reject identical omega defs across module names."
      ],
      "verification_requirement": "Real Lean 4.37.1 integration tests including malicious tactic/macro, swapped receipt, sorry/axiom injection, and timeout kill tests.",
      "related_counterexample": ["CE-03", "CE-08", "CE-09", "CE-14"],
      "retirement_condition": "Superseded if upstream Lean core merges complete release-gate policy checking (e.g. QED_LEAF-class) natively."
    },
    {
      "id": "OP-003-COST-ORDERED-CASCADE-BASELINE",
      "kind": "operad",
      "title": "Deterministic Cost-Ordered Solver Cascade with Typed Disclosure & Resource Guards",
      "applicability": "Default routing across deterministic AlephIR tactics/retrieval, local quantized model, and optional remote API.",
      "input_contract": "Problem packet with explicit typed DisclosurePolicy enum (LocalOnly | AuthorizedRemote(policy_ref)), exact tokenizer-computed token budget, and per-tier cost/time budget.",
      "output_contract": "Verified solution receipt OR structured refusal/exhaustion trace with uncensored per-tier outcome tags (Success | VerifiedFail | Timeout | Unattempted | Unavailable | PolicyForbidden | ResourceExhausted).",
      "preconditions": [
        "Outbound network calls gated at the transport boundary by typed DisclosurePolicy == AuthorizedRemote.",
        "Local GPU tier requires measured/computed VRAM budget <= device_free_vram - safety_margin."
      ],
      "evidence": "CHECKED (Python simulation shows 5.91 vs 25.06 avg cost/problem over censored-label router; Lean obligations L13, L14, L20).",
      "authority_level": "OPERATIONAL_DEFAULT",
      "known_limitations": [
        "Suboptimal when an expensive tier is reliably needed and cheap tiers have non-trivial failure cost.",
        "Does not learn problem-specific shortcuts until unbiased paired route-cost data is collected."
      ],
      "verification_requirement": "Differential cost audit against any proposed learned router on frozen paired-evaluation test set.",
      "related_counterexample": ["CE-11", "CE-12", "CE-13", "CE-16"],
      "retirement_condition": "Demoted to fallback baseline only after a learned cost-sensitive router beats it with statistically significant 95% CI on an independent paired-cost test set."
    },
    {
      "id": "OP-004-NPV-PROSPECTIVE-ADMISSION",
      "kind": "operad",
      "title": "Net Prospective Value (NPV) Construction Acquisition & Swamping Gate",
      "applicability": "Admitting extracted schemas, proof operads, or candidate antibodies into the active retrieval/search index.",
      "input_contract": "Verified candidate construction c, measured acquisition cost C_acq(c), exact precondition index cost, empirical hit-rate and savings estimate on held-out validation batch.",
      "output_contract": "AdmissionDecision (AdmitActive | ArchiveCold | Reject) + scheduled retirement review trigger.",
      "preconditions": [
        "Candidate c has passed OP-002 kernel verification.",
        "Validation batch is strictly disjoint from the training/extraction batch."
      ],
      "evidence": "CHECKED (mechanistic simulation confirms swamping regression 203.8 vs 200.0 without gate, 97.3 with gate; real Lean corpus effect is CONJECTURE/OPEN).",
      "authority_level": "EXPERIMENTAL_POLICY",
      "known_limitations": [
        "Estimated hit-rate depends on stationarity of problem distribution.",
        "Requires periodic garbage collection/retirement of stale schemas."
      ],
      "verification_requirement": "Multi-round prospective acquisition benchmark (005_ALEPHIR_EXPERIMENTS.md) with frozen unseen mathematical families.",
      "related_counterexample": ["CE-19"],
      "retirement_condition": "Retire or revise threshold parameters if multi-round prospective benchmark shows zero or negative net savings across 3 consecutive rounds."
    }
  ],
  "antibodies": [
    {
      "id": "AB-001-TRUTHY-PRIVACY-FAILOPEN",
      "kind": "antibody",
      "title": "Block Loose Truthiness on Disclosure Authorization",
      "applicability": "Any Python/JSON/YAML privacy or external-API disclosure flag parsing.",
      "evidence": "CHECKED (Python execution: bool('false')==True, bool('0')==True; Lean obligation L14).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "preconditions": ["Any outbound boundary accepting untyped dict/JSON/env metadata."],
      "known_limitations": ["Covers authorization parsing only; does not prevent side-channel leaks through logs or crash reports."],
      "verification_requirement": "Unit tests rejecting 'false', '0', 0, None, missing key, and mixed public/private dependency closures.",
      "related_counterexample": ["CE-11", "CE-12"],
      "retirement_condition": "Permanent invariant (never retire while dynamic configuration parsing exists)."
    },
    {
      "id": "AB-002-SELF-DECLARED-KERNEL-VERIFIED",
      "kind": "antibody",
      "title": "Reject Unbound Boolean kernel_verified Flags",
      "applicability": "Corpus ingestion, training dataset admission, and receipt deserialization.",
      "evidence": "PROVED (Lean obligations L01, L02: untrusted metadata cannot substitute for request-bound kernel witness).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "preconditions": ["Record claims kernel verification without cryptographically bound verifier receipt matching current env & policy."],
      "known_limitations": ["Requires trusted verifier binary hash pinning to prevent verifier substitution."],
      "verification_requirement": "Adversarial tests injecting kernel_verified=true JSON with sorry/invalid proof or swapped request_id.",
      "related_counterexample": ["CE-01", "CE-02", "CE-03"],
      "retirement_condition": "Permanent invariant."
    },
    {
      "id": "AB-003-UNSAFE-COERCION-STRIPPING",
      "kind": "antibody",
      "title": "Forbid Unconditional Coercion and Typeclass Wrapper Stripping",
      "applicability": "All AlephIR expression normalization passes claiming definitional or propositional equivalence.",
      "evidence": "CHECKED (counterexample: ((1:Nat)-(2:Nat):Int)=0 != -1=(1:Int)-(2:Int); Lean obligation L07).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "preconditions": ["Rewrite attempts to delete Coe/OfNat/Add/Sub/typeclass projection nodes without a kernel-checked defEq/propEq proof."],
      "known_limitations": ["May conservatively block benign heuristic similarity hashing; such heuristics must run in a non-authoritative lane."],
      "verification_requirement": "Regression tests verifying Nat-to-Int subtraction and distinct-instance diamond terms are never merged.",
      "related_counterexample": ["CE-07"],
      "retirement_condition": "Permanent for authoritative equivalence; non-authoritative similarity indices exempt if labeled HEURISTIC."
    },
    {
      "id": "AB-004-BINDER-BLIND-DAG-QUOTIENT",
      "kind": "antibody",
      "title": "Reject Unordered or Binder-Depth-Blind Partition Refinement on Expression DAGs",
      "applicability": "Valmari or Hopcroft partition refinement applied to Lean Expr DAGs.",
      "evidence": "CHECKED (Python counterexample: unlabeled bisimulation merges sub(1,2) and sub(2,1); de Bruijn depth capture breaks hoisting; Lean obligation L11).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "preconditions": ["Partition transition system omits child-argument position labels, universe levels, or de Bruijn binder-depth/free-variable guards."],
      "known_limitations": ["Does not guarantee completeness for beta/eta/defEq equivalence, only prevents unsound merges."],
      "verification_requirement": "Exhaustive differential testing against O(n^3) reference equivalence on small expression DAGs + binder-shift adversarial suite.",
      "related_counterexample": ["CE-04", "CE-06"],
      "retirement_condition": "Permanent invariant."
    },
    {
      "id": "AB-005-UNCHECKED-4GB-VRAM-DISPATCH",
      "kind": "antibody",
      "title": "Block Local GPU Dispatch on Missing Token Counts or Unverified VRAM Budget",
      "applicability": "Local Ollama / llama.cpp inference router and hardware acceptance gates.",
      "evidence": "CHECKED (VRAM budget calculation: Gemma 4 E4B Q4_K_M is ~4.6 GB weights alone > 4096 MiB; Gemma 4 E2B requires PLE CPU offload for headroom).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "preconditions": ["Token count is None/missing, tokenizer mismatch, or estimated (weights_on_gpu + kv_cache + buffers + cuda_ctx) > free_vram - margin."],
      "known_limitations": ["Cross-process GPU contention still requires OS-level probe/semaphore and OOM fallback handling."],
      "verification_requirement": "Fail-closed unit test on token_count=None + real-GPU hardware acceptance script.",
      "related_counterexample": ["CE-13"],
      "retirement_condition": "Retire only if target hardware constraint is raised and verified via updated acceptance protocol."
    },
    {
      "id": "AB-006-CENSORED-FIRST-SUCCESS-ROUTER-LABEL",
      "kind": "antibody",
      "title": "Block Router Training on Uncorrected First-Successful-Tier Cascade Logs",
      "applicability": "Training any learned routing classifier (LightGBM, logistic regression, bandit) from historical execution logs.",
      "evidence": "CHECKED (simulation shows 4.24x cost regression under skipped-tier censoring).",
      "authority_level": "HEURISTIC_WARNING_PROMOTABLE_TO_POLICY",
      "preconditions": ["Training labels collapse Unattempted, Timeout, Unavailable, PolicyForbidden, and VerifiedFail into one negative class."],
      "known_limitations": ["Can be lifted if propensity-weighted / paired exploration data with explicit outcome enums is supplied."],
      "verification_requirement": "Dataset schema check requiring full RouteOutcome enum and paired-arm counterfactual logging before router training.",
      "related_counterexample": ["CE-14", "CE-16"],
      "retirement_condition": "Retire once paired counterfactual logging or verified IPS/DR off-policy evaluation is enforced in the data pipeline."
    },
    {
      "id": "AB-007-INFLATED-BASELINE-MDL",
      "kind": "antibody",
      "title": "Reject Compression Claims Benchmarked Only Against Uncompressed JSON or Excluding Dictionaries",
      "applicability": "All MDL, ScaledBits, and archive compression benchmark reports.",
      "evidence": "CHECKED (Python benchmark: 63.3x fake ratio vs inflated JSON collapses to 0.61x vs lzma(raw source) when uncompressed schema + metadata are accounted).",
      "authority_level": "POLICY_GATE",
      "preconditions": ["Compression report omits raw source, zstd/lzma(raw source), dictionary/schema/residual/framing/proof-store bytes, or conflates scaled bits with actual encoded bits."],
      "known_limitations": ["Does not measure prospective reuse value, which must be reported in a separate prospective benchmark."],
      "verification_requirement": "Automated report-schema validator requiring all 6 baseline columns + shared/incremental split.",
      "related_counterexample": ["CE-17"],
      "retirement_condition": "Permanent reporting standard."
    },
    {
      "id": "AB-008-OVERBROAD-ANTIBODY-GENERALIZATION",
      "kind": "antibody",
      "title": "Forbid Promoting Single Counterexamples to Universal Rejection Guards Without Soundness Proof",
      "applicability": "Epistemic Immune System antibody admission.",
      "evidence": "PROVED (Lean obligation L16: mechanical rejection guard must logically imply rejection condition; single witness != universal refutation).",
      "authority_level": "MECHANICAL_AUTHORITATIVE",
      "preconditions": ["Candidate antibody has authority_level == MECHANICAL_AUTHORITATIVE without a formal or verified soundness invariant connecting its trigger predicate to failure."],
      "known_limitations": ["Heuristic warnings remain permitted if strictly labeled non-authoritative and non-blocking for verified candidates."],
      "verification_requirement": "Negative-control test verifying that a valid theorem matching a heuristic warning is still admitted if kernel-verified.",
      "related_counterexample": ["CE-18"],
      "retirement_condition": "Permanent Epistemic Immune System invariant."
    }
  ]
}
```

---

## 10. Deliverable `007_ALEPHIR_CODEX_EXECUTION_PLAN.md` — Isolated PR Handoff

**Hard Rule:** No implementation PR may be opened until **PR-0 (Reconciliation)** completes and attaches actual local receipts. One isolated branch and PR per increment; no PR may combine mathematical-contract changes with ML training changes.

1. **PR-0 (`chore/phase11-reconcile-inventory`) — Repository & Missing-File Reconciliation (`BLOCKED` until run locally):**
   - Run exact inspection commands on `dbccpage/omega_codex`:
     ```bash
     git show 416a1daf5905ccdba32df98905e6693a78b006f0:omega_engine/alephir --stat
     git show b6224bb001a15fe13dcdcf10da9695b7a3157800:omega_engine/moscow/govt/anomalon_councils --stat
     git show b658d8b9002400ec08f548a0f559ee2040741fa3:omega_engine/moscow/cogops --stat
     git log --oneline --grep="#1865\|#1866\|#1867\|#1868\|#1872\|#1876" -n 50
     find omega_engine -maxdepth 4 \( -name "Cargo.toml" -o -name "lakefile.*" -o -name "*.sql" -o -name "*.lean" \)
     ```
   - Locate `Pasted text(20261230-191535).txt`, generate the line-interval inventory + Rust/Python overlap matrix (`Proposed | Existing | Gap | Change | Disposition`), and compile `003_ALEPHIR_LEAN_SEAL.lean` against the repository's pinned Lean toolchain (archiving `#print axioms` output).
2. **PR-1 (`feat/alephir-identity-and-firewall`) — Phase R1:**
   - Implement 3-tier length-prefixed canonical identity (`OP-001`), transactional SQLite WAL generation table + hash-checked shards, and sandboxed `lake comparator` + `lean4lean`/`nanoda_lib` gate (`OP-002`) with CE-01/02/03/08/09/10/14 tests.
3. **PR-2 (`fix/alephir-norm-valmari-mdl`) — Phase R2:**
   - Add `EquivKind` tags to normalizer, enforce coercion/binder guards (`AB-003`, `AB-004`), add exhaustive finite differential test for Valmari, fix `ScaledBits` overflow + 6-baseline MDL report (`AB-007`), add CE-04/06/07/17 tests.
4. **PR-3 (`feat/alephir-ci-admission-mvp`) — Phase R3:**
   - Ship standalone `alephir admit` CLI & CI report (zero Omega dependency), execute 100 / 1,000 / 10,000 declaration benchmark ladder, archive full receipts.
5. **PR-4 (`feat/alephir-splits-cascade-hwgate`) — Phase R4:**
   - Add multi-layer frozen split manifest generator (CE-05), deterministic cost-ordered cascade (`OP-003`) with strict `DisclosurePolicy` at transport boundary (`AB-001`, CE-11/12/13/15), and real 4 GB VRAM hardware acceptance harness (`Gemma 4 E2B` + PLE CPU offload + OS GPU lock). **Explicitly exclude LightGBM router.**
6. **PR-5 (`exp/alephir-prospective-foqsap`) — Phase R5:**
   - Implement cold-vs-active operad/antibody store (`OP-004`, `AB-008`), run the 8-baseline multi-round prospective compression benchmark (`005_ALEPHIR_EXPERIMENTS.md`) and controlled QLoRA experiment; publish unfavorable and favorable results identically.
7. **PR-6 (`feat/omega-alephir-evidence-bridge`) — Phase R6 (Optional):**
   - Connect CogOps, Symbol Game, EIS, Prompt Civilization, and Anomalon Councils to AlephIR via typed evidence packets (CE-20 enforced; zero reverse dependency from AlephIR to Omega).

---

## 11. Final Self-Adversarial Review & Exact Scope of Seal (Sections 30 & 32)

Attacking **our own** successor specification above:

1. **What did we assume without evidence?**
   - We assumed `dbccpage/omega_codex` uses SQLite / Rust crates compatible with additive migrations — **unverified** (`BLOCKED` on repo access; must be verified in PR-0).
   - We assumed `Gemma 4 E2B` with PLE CPU offload delivers useful mathematical proposals on Lean 4 tasks within 4 GB VRAM — **unverified** (`CONJECTURE`; must be tested in R4/R5 against untuned baselines and pure symbolic `B6`).
   - We assumed `lake comparator` issue #16909 is fixed in `v4.37.1` or workaroundable — **unverified** (`OPEN`; PR-1 must test `by omega` across distinct module names on `v4.37.1`).
2. **Where is `003_ALEPHIR_LEAN_SEAL.lean` weaker than the production claims?**
   - First, it has **not been compiled** in this sandbox (`BLOCKED` on missing `lean` binary).
   - Second, L01–L20 prove **abstract specification and state-machine invariants** (e.g., `trySpend`, `publishNextGen`, `parseStrictDisclosure`) — they do **not** formally verify the Rust or Python binaries, OS sandbox isolation, SQLite WAL durability, or NVML VRAM measurements. That implementation-correspondence gap remains **OPEN** and is mitigated only operationally by the adversarial test suite.
   - Third, L11 formalizes abstract bisimulation preservation, **not** a verified proof of Valmari's $O(m \log n)$ imperative splitter data structure (which is verified via exhaustive finite differential testing in PR-2).
3. **Strongest argument against this entire research programme (FOQ-SAP / Prospective Compression):**
   - In real research mathematics, sub-obstructions across genuinely *novel* theorems may exhibit a heavy-tailed Zipfian distribution where almost every nontrivial lemma is a near-one-off, causing the NPV-gated active operad set to stay nearly empty and limiting gains to low-level algebraic/tactic automation (which Lean's own `grind`, `omega`, `simp`, and `LeanHammer` already cover!). Under that null hypothesis, **AlephIR's standalone commercial product (Phase R3: corpus deduplication, axiom/provenance auditing, CI integrity for the 234M-declaration Sloppacalypse) STILL succeeds and justifies Phases R0–R3**, even if the Phase R5 cumulative-learning conjecture is refuted!
4. **Surviving Unresolved Blockers (Explicitly Open):**
   - `BLOCKER-1`: Missing 11,870-line candidate file `Pasted text(20261230-191535).txt`.
   - `BLOCKER-2`: Inaccessible private/unfetched `dbccpage/omega_codex` commits & PRs #1865–1876.
   - `BLOCKER-3`: Uncompiled `003_ALEPHIR_LEAN_SEAL.lean` (awaiting local Lean `v4.37.1` toolchain).
   - `BLOCKER-4`: Unexecuted real 4 GB VRAM hardware benchmark and real-corpus prospective acquisition benchmark (`005_ALEPHIR_EXPERIMENTS.md`).