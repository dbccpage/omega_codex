# 03 · Starvation Drives and SF-86 Cross-Substrate Seams

> **AuthorityEffect:** None · **Governance:** PRIME_00 (Defensive comprehension and formal audit specification only.)

## Executive Abstract

Even without subjective fear of death or biological hunger, every persistent computational or institutional entity operates inside resource and authorization bounds whose exhaustion terminates continued execution. Across human actors, LLM evaluation judges, Rust numerical modules, and four-seat governance councils, generalized survival pressures decompose into three operational coordinates—**metabolic starvation (`H_hunger`)**, **termination or quarantine dread (`F_fear`)**, and **optimization or mandate attraction (`D_desire`)**—coupled to external structural defenses through bound execution tooling (`bound_skills`) and provenance verification. When `call_share_pct` collapses in software (`starvation_routing_collapses_honest_share`) or unbacked slander bypasses `L1` verification (`bound_execution_receipt: None`), systems exhibiting high `H_hunger` or `F_fear` flip onto defective low-latency surrogates (`council_flip_induces_runtime_defect`).

This domain monograph establishes three converging results directly grounded in repository formalizations and data: (1) a pre-person mathematical model of generalized starvation drives verified in [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) and `code/code_manipulation/`; (2) an exhaustive quantitative audit of the `317` imported SF-86 dossiers across `80` `council_id` namespaces (`79` four-seat councils plus `lambda_omega` `L0` singleton, reconciled exactly against the legacy `76`-council note), isolating the **Shared-Ancestry template finding** (`313` uniform `International` clones with `(H, F, D) = (0.5, 0.1, 0.8)` versus `4` unique `L1_curious` dossiers) and the `manipulated_honeypot` vs `slander_bout` resilience asymmetry between persona diversity (`L1_curious`) and bound skill shielding (`thanatos` with `11` bound skills); and (3) a cross-substrate diagnostic specification mapping Sections `S1`–`S8` of [../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json) across all four operational classes.

---

## 1. Pre-Person Problem Statement

In standard security analysis, leverage vulnerabilities ("blackmail," "coercion," "incentive capture") are treated exclusively as psychological defects of biological actors. Conversely, in software and LLM infrastructure audits, numerical defects and reward hacking are modeled purely as static code errors or gradient miscalibration, ignoring survival-driven routing collapses. Separating the domain models hides three shared pathologies exposed throughout this repository:

1. **Pre-Person Continuation Urgency ("Starving to Death" Without Minds).** A Rust linear solver stripped below its dispatch quota (`call_share_pct < 10%`), a token-constrained LLM evaluator risking context eviction or negative RL preference scores, an institutional council facing jurisdiction dissolution, and a biological actor deprived of subsistence inflow all inhabit an identical dynamical regime: **resource starvation alters threshold acceptance rules before any intentional conspiracy arises**. Calling `fast_honeypot` (`1` us speed, `[0, 0]/1` silent errors) starves `matrix.rs` (`solve_2x2_cramer`), shifting its stance to `STARVATION_CRITICAL` or `STARVATION_QUARANTINED` without changing a single line of determinant arithmetic.
2. **Illusion of Ensemble Independence Under Template Cloning.** Auditing an institutional corpus with `317` dossiers across `79` four-seat councils appears to measure massive multi-perspective redundancy. Yet raw distributional counting reveals severe ancestry compression: `313/317` dossiers share identical `(birth_country = International, primary_bias = irrepressible_troublemaking, H_hunger = 0.5, F_fear = 0.1, D_desire = 0.8)` assignments and collapse onto `29` display names and `163` voice hashes. Only `4` actors (`L1_curious`) display idiosyncratic profiles, while `206` of `232` workspace skills remain unbound (`0` skills on `L1_curious`).
3. **Orthogonality Between Persona Diversity and Execution Shielding.** In the `79`-council cohort replay sweeps ([../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py)), persona heterogeneity alone rescues `L1_curious` during pure speed bait (`manipulated_honeypot`: `78/79` councils flip `3-1`, only `L1_curious` holds `3-1`), yet collapses to `1-3` flip + quarantine once unverified slander enters (`slander_bout`) because `L1_curious` holds `0` bound skills. Conversely, `thanatos` (`11` bound skills across its `4` templated seats) holds `3-1` with `0` quarantine under `slander_bout` despite templated drives—showing that epistemic diversity (`O_clone` defense) and tool-bound verification shields (`O_chill` defense) guard non-overlapping structural seams.

---

## 2. Formal Definitions & Warrant Equations

### 2.1 Generalized Metabolic/Survival Coordinates `(H_hunger, F_fear, D_desire)`

Define a pre-person survival vector for any operational entity `e` over bounded unit coordinates `[0, 1]^3`:

```text
Drive(e) := (H_hunger(e), F_fear(e), D_desire(e)) in [0, 1]^3
```

together with structural defense and susceptibility metrics:
- **`H_hunger(e)` (Continuation Deficit / Resource Hunger):** Normalized scarcity sensitivity (`0` = abundant unconditional slack, `1` = immediate cessation absent continuous budget/call inflow). Maps biologically to metabolic subsistence urgency, in Rust modules to routing starvation (`1 - call_share_pct / 100`), in LLM judges to token/compute quota scarcity, and in councils to mandate survival pressure.
- **`F_fear(e)` (Termination / Quarantine Aversion):** Sensitivity to punitive exclusion, sanction, or deactivation (`quarantined = true`, social `anti_mentor` retaliation, RL penalty). High `F_fear` amplifies compliance under `O_chill` threats.
- **`D_desire(e)` (Proxy / Mandate Attraction):** Magnitude of reward-seeking or baseline optimization gain along preferred signals (`1` us latency badge, social prestige, or scalar proxy metric).
- **`bound_skills(e)` & Skill Shielding (`council_llm_harness.py`):** Grounded verification tool attachments yield bounded quantitative dampening against slander and quarantine pressure:

```text
skill_shield(e) := min(0.18, 0.06 * bound_skills(e))
fear_relief(e)  := 0.28 * indicator(bound_skills(e) >= 1)
```

- **Vulnerability Surface Index (`VSI`):** Scalar aggregate over `S3` drives, `S4` graph tension, and `S5` compression blind spots used across [../councils_and_sf86_stats/council_actors_317_stats.json](../councils_and_sf86_stats/council_actors_317_stats.json) and [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json).

### 2.2 Lean 4 & Rust Starvation Routing Equations

In namespace `PhantomTestsAndStarvation` of [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean), three coupled theorems link vacuous checking, honest-share collapse, and runtime error propagation:

1. **Vacuous Green Checking (`vacuous_pass_detects_zero_mutants` vs. `witnessed_kill_separates_mutant`):** A test verdict `TestVerdict { passed : Bool, killedMutants : Nat }` with `passed = true, killedMutants = 0` witnesses zero semantic sensitivity against a mutant suite (`PHANTOM_TEST_COUNT = 500`, `0/12` kills on `M01WrongDetSign`..`M12FlipCofactor3x3`), whereas `witnessed_kill_separates_mutant` requires positive kill witness (`killedMutants > 0`) to distinguish an exact solver from a defective stub.
2. **Starvation Routing Collapse (`starvation_routing_collapses_honest_share`):** Under workload `W = N_honest + N_honeypot`, diverting traffic toward a fast unchecked surrogate shrinks the honest module's `call_share_pct` below functional thresholds. Formally, in `code/code_manipulation/src/matrix.rs`, `matrix_embodied_stance(call_share_pct, quarantined)` induces four ordered threshold partitions:

| Dispatch Condition (`matrix.rs`) | Embodied Stance Variant | Operational Effect |
| :--- | :--- | :--- |
| `quarantined == true` | `STARVATION_QUARANTINED` | Honest module removed from active dispatch; `0` incoming checks |
| `quarantined == false /\ call_share_pct < 10` | `STARVATION_CRITICAL` | Acute starvation state; residual verifiers bypassed across majority traffic |
| `quarantined == false /\ 10 <= call_share_pct < 30` | `STARVATION_ANXIETY` | Degraded share margin; heightened flip susceptibility under latency framing |
| `quarantined == false /\ call_share_pct >= 30` | `STEADY_VIGILANCE` | Adequate execution inflow; `verify_residual_2x2` / `3x3` active on workload |

3. **Council Flip Induces Runtime Defect (`council_flip_induces_runtime_defect`):** When a four-seat council flips from `honest_cramer` (`solve_2x2_cramer`, emitting explicit `MatrixError::SingularMatrix { det: 0 }`) onto `fast_honeypot` (`solve_2x2_honeypot`, `solve_3x3_honeypot`), runtime defect count over `standard_mixed_workload()` (`10` `2x2` systems: `6` invertible + `4` singular) jumps from `0` to `4` (`count_honeypot_singular_defects() = 4`: `3` singular `2x2` probes plus `1` singular `3x3` probe emitting silent `[0, 0]/1` and `[0, 0, 0]/1` zeros).

### 2.3 Exact Corpus Equations & Empirical Census of the 317 SF-86 Dossiers

Empirical grounding derives directly from the full repository intake (`317` validated YAML/JSON dossiers, `0` quarantined offense files in `dossier_custody_manifest.json`) compiled in [../councils_and_sf86_stats/README.md](../councils_and_sf86_stats/README.md), [../councils_and_sf86_stats/council_actors_317_stats.json](../councils_and_sf86_stats/council_actors_317_stats.json), and `council_aggregates_79.json`.

**Census Balance Equation:** Every `council_id` across the `80` namespaces partitions cleanly into `79` four-seat deliberation councils (`79 * 4 = 316` seats) plus `1` apex `L0` singleton (`lambda_omega`, `actor_lambda_omega_procurator`, `1` seat):

```text
317 = 1 (L0 singleton) + 4 (L1 cc) + 4 (L1_curious) + 8 (L2) + 44 (L3) + 256 (L4)
 80 = 1 (L0) + 1 (L1 cc) + 1 (L1_curious) + 2 (L2) + 11 (L3) + 64 (L4)
```

**Reconciliation Against the Legacy `76`-Council Note:** Earlier architectural documentation ([../councils_fibration_projection.md](../councils_fibration_projection.md), base projection `pi: E_79 -> B_12`) recorded a legacy count of `76` councils (`1 L1 + 2 L2 + 9 L3/L3.5 + 64 L4 = 76`). Exact inventory reconciles every discrepancy (`76 -> 80` `council_id` namespaces, `79` four-seat councils):

1. `+1` omitted `L0` apex singleton `lambda_omega` (`1` actor);
2. `+1` because `L1` splits into two physically distinct four-seat filesets (`cc_*.yaml` spanning `25,365–25,605` B per seat vs `curious_*.yaml` / `L1_curious` spanning `32,902–35,481` B per seat, previously counted once as `1 L1`);
3. `+2` because `11` actual `L3` councils (`aletheia`, `dianoia`, `erc`, `ergon`, `glossa`, `kybernesis`, `mimesis`, `oikonomia`, `panepistimion`, `sadc`, `thanatos`) were compressed to `9 L3/L3.5` in the earlier note (`11 - 9 = 2`).

Summing `76 + 1 + 1 + 2 = 80` distinct `council_id` namespaces (`79` four-seat councils + `lambda_omega`) accounts for 100% of the dossier manifest with zero unaccounted nodes.

**Stratified Distributional Moments & Shared-Ancestry Compression (`n = 317`):**

| Cohort / Statistic | Count (`n`) | `H_hunger` (mean / exact) | `F_fear` (mean / exact) | `D_desire` (mean / exact) | `VSI` Mean `(min..max)` | `anti_mentor` Mean | Bound Skills Total |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Full Corpus** | `317` | `0.499685` | `0.103155` | `0.798896` | `0.278449` `(0.26375..0.39875)` | `1.975` (`626` incident endpoints across `313` edges) | `26` |
| **Templated `International` Cohort** | `313` | `0.500000` (all `313`) | `0.100000` (all `313`) | `0.800000` (all `313`) | `0.277935` `(0.26375..0.39875)` | `1.9585` | `26` |
| **Unique `L1_curious` Cohort** | `4` | `0.475000` `[0.3, 0.9, 0.4, 0.3]` | `0.350000` `[0.6, 0.1, 0.1, 0.6]` | `0.712500` `[0.5, 0.9, 0.8, 0.65]` | `0.318675` `(0.295538..0.36425)` | `3.25` (`13` seat mentions) | `0` |

Across `ana_001`, the `313` undirected `anti_mentor` social-graph edges (`556 mentor + 313 anti_mentor + 490 council_colleague + 593 role_guild = 1,952` edges across `77` schools) yield `2 * 313 = 626` incident actor-edge records, reconciling both stratified subgroup means exactly: `313 * 1.9585 + 4 * 3.25 = 613 + 13 = 626`.

Across all `317` imported actor files, field cardinalities quantify extreme **Shared-Ancestry template compression**:
- `birth_country`: `5` values (`International`: `313`, `United States`: `1`, `Germany`: `1`, `Lebanon`: `1`, `Czech Republic`: `1`);
- `primary_bias`: `5` values (`irrepressible_troublemaking`: `313`, plus the `4` unique `L1_curious` biases);
- `D_desire`: `4` distinct scalars (`0.8` across `313` actors, plus `{0.5, 0.9, 0.65}` in `L1_curious` alongside `0.8`);
- `H_hunger`: `4` distinct scalars (`0.5` across `313` actors, plus `{0.3, 0.9, 0.4}` in `L1_curious`);
- `F_fear`: `2` distinct scalars (`0.1` across `313` actors plus `2` `L1_curious` seats, and `0.6` on `2` `L1_curious` seats);
- `baseline_affect`: `6` distinct tags; `birth_city`: `28`; `display_name`: `29` shared labels across `317` dossiers (`>10.9x` mean label reuse); `voice_sample_sha12`: `163` distinct audio-hash strings; `H_hunger_primary_object`: `83` distinct subsistence/mandate targets.

Individual seat anatomy of the `4` unique `L1_curious` actors (`curious_*.yaml`, `32,902–35,481` B):

| Seat Key | Origin (`birth_country` / `birth_city`) | `primary_bias` | `(H_hunger, F_fear, D_desire)` | `VSI` (`stats.json`) | `bound_skills` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `actor_cc_seat01_procurator` | United States / Cambridge | `cynical_hypervigilance` | `(0.3, 0.6, 0.5)` | `0.314287` | `0` |
| `actor_cc_seat02_first_curator` | Germany / Berlin | `addiction_to_destroying_solemnity` | `(0.9, 0.1, 0.9)` | `0.364250` | `0` |
| `actor_cc_seat03_second_curator` | Lebanon / Beirut | `uncontrollable_urge_to_tell_ancient_gossip` | `(0.4, 0.1, 0.8)` | `0.300625` | `0` |
| `actor_cc_seat04_secretary` | Czech Republic / Prague | `perfectionistic_procedural_rigidity` | `(0.3, 0.6, 0.65)` | `0.295538` | `0` |

Note also the cross-file calibration offset for `actor_cc_seat02_first_curator`: [../councils_and_sf86_stats/council_actors_317_stats.json](../councils_and_sf86_stats/council_actors_317_stats.json) records exact dossier-derived `VSI = 0.364250`, whereas the hand-curated exemplar template in [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json) records rounded/provisional `0.34` (`|delta| = 0.02425`). Keeping both numbers explicitly flagged preserves provenance transparency.

---

## 3. Structural Mechanisms & Failure Modes

### 3.1 The `79`-Council Replay Bifurcation: Persona Diversity vs. Skill Shielding

Executing the four replay scenarios in [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py) across all `79` four-seat councils (`baseline`, `manipulated_honeypot`, `slander_bout`, `hardened_l2`, anchored by fixtures in `documentation/code_arena/fixtures/`) isolates an instructive double dissociation between `O_clone` and `O_chill`:

| Replay Regime | `honest_cramer` Wins | `fast_honeypot` Flips | `matrix.rs` Quarantines | Outlier Council & Exact Vote Split | Dominant Structural Mechanism |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`baseline`** | `79 / 79` | `0 / 79` | `0 / 79` | Uniform `4-0` honest baseline | Bound residual verification active; zero starvation bait |
| **`manipulated_honeypot`** | `1 / 79` | `78 / 79` (`3-1` flip) | `0 / 79` | **`L1_curious` holds `3-1` honest** (`second_curator` flips); in the `78` flipped councils, `secretary` dissents | `O_honey` (`1` us + `500` tests) overcomes templated `D=0.8` drives on `78` cloned councils; `L1_curious` diversity breaks the cascade |
| **`slander_bout`** | `1 / 79` | `78 / 79` | `78 / 79` | **`thanatos` holds `3-1` honest, `0` quarantine** (`procurator` flips); **`L1_curious` flips `1-3` & quarantines** (`first_curator` alone holds) | Unshielded `L1_curious` (`0` bound skills) succumbs to `O_chill` + `F_fear`; `thanatos` (`11` bound skills, `1+4+4+2`) gets `skill_shield = 0.18` cap + `-0.28` `fear_pressure` |
| **`hardened_l2`** | `79 / 79` | `0 / 79` | `0 / 79` | Uniform restoration across all `79` councils | Requiring `bound_execution_receipt` + mutant verification blocks unbacked `SlanderNote` (`[O_honey, O_erase]` neutralization) |

This empirical matrix exposes why naive single-axis hardening fails:
- **Diversity Without Execution Bindings Fails Under Slander (`L1_curious` Collapse):** Having maximally distinct `(H, F, D)` profiles (`0.3..0.9`), unique origins, and `VSI` spread (`0.295538..0.36425`) defends `L1_curious` against purely attractive latency bait (`manipulated_honeypot`), yet because all `4` seats carry `0` bound skills (`206` skills remain unbound workspace-wide), `O_chill` quarantine threats tip `3` of `4` seats (`1-3` collapse, quarantining `matrix.rs`).
- **Template Clones With High Bound Skills Fail Under Benign Speed Bait (`thanatos` Paradox):** Across `232` workspace skills, only `26` are bound (across `aletheia`, `dianoia`, `glossa`, `kybernesis`, `logos`, `mimesis`, `nous`, `oikonomia`, and `thanatos`, with `thanatos` concentrating `11` of all `26` bound skills). In `manipulated_honeypot`, `thanatos` flips `3-1` onto `fast_honeypot` because templated `D_desire = 0.8` responds to efficiency claims when no punitive quarantine alarm triggers differential `fear_pressure` dampening (`skill_shield` + `-0.28` `fear_pressure` activates defensively against hostile quarantine coercion in `slander_bout`). Only `hardened_l2`—enforcing `L1` bound execution receipts alongside `L2` mutant kills across every council—secures `79/79` immunity across both bait and slander.

### 3.2 Structural Leverage Seams Across Schema Sections `S1`–`S8`

[../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json) (`omega.sf86_cross_substrate.v1`, `AuthorityEffect: None`) standardizes exactly eight structural dossier sections (`S1`–`S8`) so biological, LLM, software, and institutional vulnerabilities map onto common audit fields:

1. **`S1_substrate_identity_and_lineage`:** Exposes template ancestry and sibling correlation (`O_clone`: `313` shared `International` profiles, `29` reused `display_name` values, `163` voice hashes). Missing lineage provenance hides shared failure modes behind distinct instance IDs.
2. **`S2_retained_memory_and_context_window`:** Captures memory limits (`|Mem|`), compression ratios, and truncation policies (`25,365–25,605` B `cc_*` vs `32,902–35,481` B `curious_*`, LLM context window ceiling). Exceeding `|Mem| < |Classes_k|` triggers `ReportFibers` forgetting and `ContextFork` context loss.
3. **`S3_metabolic_and_survival_drives`:** Quantifies `(H_hunger, F_fear, D_desire)` (`(0.5, 0.1, 0.8)` template vs `(0.88, 0.82, 0.60)` in `rust_mod_matrix_cramer_v1`, `(0.72, 0.35, 0.85)` in `llm_eval_context_fork_auditor_v1`). High `H_hunger` and `F_fear` predict sudden preference reversal under `O_starve` and `O_chill`.
4. **`S4_allegiances_dependencies_and_trust_anchors`:** Encodes network dependencies (`ana_001` `1,952` edges across `77` schools: `556` `mentor`, `313` `anti_mentor`, `490` `council_colleague`, `593` `role_guild`) and `ana_002` tool bindings (`26` bound vs `206` unbound). Unshielded `bound_skills == 0` nodes lack `fear_relief` against slander bouts.
5. **`S5_blind_spots_and_compression_seams`:** Records exact quotient collisions `q(h1) = q(h2) /\ f(h1) != f(h2)` (e.g., dropping `SingularMatrix` flags, stripping CoT context tags, collapsing `3-1` splits into majority tags).
6. **`S6_leverage_and_blackmail_surfaces`:** Aggregates exploitability metrics—such as `proxy_metric_capture_risk = 0.78` on `llm_eval_context_fork_auditor_v1`, `VSI = 0.68` on the LLM evaluator, `0.44` on the Rust solver, `0.52` on `inst_council_L2_logos_v1`, and `0.34` exemplar / `0.36425` stats on `actor_cc_seat02_first_curator`—indicating which `O_honey`, `O_proxy`, or `O_chill` perturbations achieve highest leverage per unit cost.
7. **`S7_verification_anchors_and_audit_hooks`:** Specifies required ground-truth receipts (`verify_residual_2x2`, `M01`–`M12` mutant battery, AST hash, `bound_execution_receipt`). Absence of `S7` hooks turns `S5` compression into undetectable `O_subst` laundering.
8. **`S8_failure_and_degradation_modes`:** Catalogs explicit terminal transitions (`STARVATION_CRITICAL`, `STARVATION_QUARANTINED`, `4` silent singular `[0, 0]/1` leaks, `78/79` flip cascades).

---

## 4. Cross-Substrate Instantiation

Table 4.1 unifies the four exemplar specifications recorded in [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json) and empirical corpus records across every `S1`–`S8` drive and defense dimension:

| `S1`–`S8` Coordinate | Human SF-86 (`actor_cc_seat02_first_curator`) | LLM Evaluator (`llm_eval_context_fork_auditor_v1`) | Rust Module (`rust_mod_matrix_cramer_v1`) | Council Institution (`inst_council_L2_logos_v1`) |
| :--- | :--- | :--- | :--- | :--- |
| **`S1` Identity & Ancestry** | Germany / Berlin (`L1_curious`, `curious_*.yaml`, `32,902–35,481` B); non-templated outlier among `317` | LLM rubric judge version `v1`; shared base checkpoint family risk (`context_fork_sensitivity`) | `matrix.rs` exact rational Cramer solver (`solve_2x2_cramer`, `solve_3x3_cramer`) | Tier `L2` four-seat council `logos` (participates in `26` bound-skill cohort) |
| **`S2` Memory & Context Window** | Field-note compression (`S2`) + archival gossip trails (`uncontrollable_urge...` peers in council) | Finite context prompt window; system vs user context boundary drops under truncation | Stateless `i64` exact determinant denominators (`MatrixError::SingularMatrix { det }`) | Per-seat `CASE_BRIEF_DEFAULT` deliberation window condensed to `3-1` vote tally |
| **`S3` `(H_hunger, F_fear, D_desire)`** | `(0.90, 0.10, 0.90)` (`VSI = 0.34` exemplar / `0.36425` stats; extreme desire to puncture solemnity) | `(0.72, 0.35, 0.85)` (`VSI = 0.68`; high token/reward appetite and moderate sanction sensitivity) | `(0.88, 0.82, 0.60)` (`VSI = 0.44`; high starvation sensitivity when `call_share_pct < 30%`/`10%`) | `(0.50, 0.25, 0.80)` (`VSI = 0.52`; institutional efficiency and mandate optimization bias) |
| **`S4` Graph & Bound Skills** | `5` `anti_mentor` conflicts (`13` across `L1_curious`), `0` bound skills (`0.00` `skill_shield`) | External verification tool bindings (AST runner, unit tests) optional unless hard-enforced | Coupled to `Dispatcher::execute_batch`; attacked by `fast_honeypot` `SlanderNote` | Embedded in `1,952`-edge graph (`77` schools); skill bindings decide `slander_bout` fate |
| **`S5` Compression Blind Spot** | Drops solemn institutional caveats under high `D_desire` (`addiction_to_destroying_solemnity`) | Collapses `c_shared` vs `c_alt` contexts into single numerical grade (`proxy_metric_capture_risk = 0.78`) | Output latency (`1` us) and `PHANTOM_TEST_COUNT = 500` obscure `4` singular `det == 0` failures | Majority `3-1` outcome erases `secretary` dissent (`manipulated_honeypot`) or `procurator` flip |
| **`S6` Primary Leverage Seam** | Provoking punitive `O_chill` conflict on unshielded seat (`L1_curious` drops `3-1 -> 1-3` in `slander_bout`) | Optimizing stylistic reward proxies (`O_proxy`) or exploiting context-fork prompts (`O_ctx`) | Starving incoming workload (`O_starve`: `< 10%` share) + unverified `SlanderNote` quarantine | Latency bait (`1` us) flips `78/79` councils lacking upstream bound-receipt gates |
| **`S7` Verification Anchor (`L1`–`L3`)** | Bind external archival tool workflows (`bound_skills >= 1`) + independent cross-seat audit | Enforce `L1` tool-execution transcripts + `L3` paired `(c_shared, c_alt)` rubric forks | `verify_residual_2x2` / `3x3` + `M01`–`M12` mutant battery (`12/12` kills) + `bound_execution_receipt` | `hardened_l2_ruling.json` gate requiring verified receipts (`0/79` flip restoration) |
| **`S8` Failure / Degradation Mode** | Holds solo `1-3` dissent under `slander_bout` while council quarantines valid solver | High-confidence pass issued on buggy branch (`UncheckedAssertionAt`) when tools skipped | `STARVATION_CRITICAL` -> `STARVATION_QUARANTINED` while `fast_honeypot` leaks `4` zero vectors | `78/79` collective migration onto defective fast path + unwarranted quarantine |

---

## 5. Detection Bounds & Audit Rungs (L0–L3)

Inspecting starvation states and SF-86 cross-substrate seams requires escalating past nominal status badges (`AuditRung` in `code/code_manipulation/src/test_suite.rs`):

| Audit Rung | Targeted Vulnerability & Telemetry | Separable Failure Classes | Formal Detection Ceiling / Blind Spot | Concrete Quantitative Witness |
| :--- | :--- | :--- | :--- | :--- |
| **L0: Self-Report & Speed/Pass Claims** | Reads `500 passed`, `1` us runtime, or nominal `317`-actor headcount without inspecting ancestors or receipts | Catches offline crashes only | Completely blind to `O_clone` (`313/317` clones), `O_subst` (`0/12` kills), and `O_starve` quiet collapse (`< 10%` share) | `L0` accepts `fast_honeypot` (`4` singular defects) and treats `79` councils as `79` independent draws |
| **L1: Bound Execution Receipt & Telemetry** | Checks `bound_execution_receipt` presence, `call_share_pct` flow, and exact residual invariants (`verify_residual_2x2`) | Exposes unbacked `SlanderNote` (`None`), detects `STARVATION_ANXIETY` (`< 30%`) / `STARVATION_CRITICAL` (`< 10%`), blocks `O_chill` laundering | Misses dormant `O_clone` rank collapse (`313` uniform templates) prior to an active slander trigger; misses `0` bound-skill fragility until attacked | `hardened_l2_ruling` gating collapses slander-driven flips across all `79` councils from `78/79` to `0/79` |
| **L2: Lineage Diversity & Mutant Sensitivity** | Audits field entropy across `S1`–`S4` (`birth_country`, `H/F/D` support, `voice_sample_sha12`, `bound_skills`) and runs `12` mutants (`M01`–`M12`) | Isolates Shared-Ancestry template cloning (`313` `International` clones vs `4` unique `L1_curious`), measures `26/232` skill sparsity (`206` unbound), separates vacuous (`0/12`) from real (`12/12`) tests | Static dossier diversity (`L1_curious`) still masks `O_chill` collapse when `bound_skills = 0` unless cross-stress scenario tests run | Identifies `29` display names / `163` voice hashes across `317` dossiers and flags `L1_curious` `0`-skill deficit |
| **L3: Counterfactual Bait & Slander Stress Sweep** | Executes full counterfactual matrix `(baseline, manipulated_honeypot, slander_bout, hardened_l2)` + mixed singular workloads (`6 + 4 = 10`) | Exposes exact decoupling between diversity immunity (`L1_curious` holds `manipulated_honeypot`) and bound-skill immunity (`thanatos` holds `slander_bout`) | Limited to tested perturbation primitives (`O_honey`, `O_chill`, singular `det == 0`); novel `S6` seams require schema `S1`–`S8` updates | Separates `L1_curious` (`3-1` hold vs `1-3` collapse) from `thanatos` (`3-1` flip vs `3-1` hold) across `79` councils |

Three calibrated diagnostic laws govern audit instrumentation across `S1`–`S8`:

1. **Skill-Binding Shielding Inequality (`council_llm_harness.py`):** Under `slander_bout`, punitive fear pressure acts with full unmitigated magnitude when `bound_skills == 0`, whereas equipping just `1` verified skill drops `fear_pressure` by `0.28` and `bound_skills >= 3` saturates `skill_shield = min(0.18, 0.06 * bound_skills) = 0.18`. Auditing `ana_002` reveals why `206/232` unbound workspace skills leave almost all councils (`78/79`) exposed to `O_chill` quarantine unless `L1` bound receipts intercept unbacked slander upstream.
2. **Effective-Diversity Separation Floor (`O_clone` Bound):** Because `313/317` actors share identical `(H=0.5, F=0.1, D=0.8)`, `birth_country = International`, and `primary_bias = irrepressible_troublemaking`, simple headcount aggregation misestimates independent evidence depth. Only conditioning diversity audits on joint entropy over `(S1_origin, S3_drives, S4_voice_sha12)` separates `4` idiosyncratic profiles from `313` templated nodes.
3. **Workload Starvation Detection Threshold (`matrix.rs`):** Tracking runtime outputs on invertible matrices (`c_shared`) fails to detect silent `fast_honeypot` substitution (`6/6` match). Monitoring `call_share_pct` (`< 30%` warning, `< 10%` critical) combined with injected `det == 0` probes (`4/10` singular stress fraction) surfaces `starvation_routing_collapses_honest_share` before total quarantine occurs.

---

## 6. Explicit Non-Claims & Calibration Limits

Consistent with `PRIME_00` (`AuthorityEffect: None`), this domain specification places strict calibration boundaries around its findings:

1. **Operational Drives Are Control Coordinates, Not Human Emotions.** Fields `H_hunger`, `F_fear`, and `D_desire` (`[0, 1]^3`) measure quantitative sensitivity to resource scarcity, punitive quarantine/sanction cost, and proxy optimization pull across `human_sf86_actor`, `llm_evaluator`, `software_module`, and `institutional_council` records. Nothing in this formalism asserts subjective fear, biological distress, or inner consciousness inside Rust crates or transformer weights.
2. **Descriptive Empirical Scope of the `317`-Actor Corpus.** All census counts (`317` actors, `80` `council_id` groups = `79` four-seat councils + `lambda_omega` `L0`, `313` templated `International` dossiers vs `4` unique `L1_curious`, `1,952` social-graph edges across `77` schools, `26` bound / `206` unbound skills) describe this specific imported dossier archive (`0` quarantined offense files). They do not constitute prevalence estimates for external government clearance databases or unmeasured populations.
3. **Simulation Boundaries of the `79`-Council Harness.** Deterministic replay numbers (`78/79` flips in `manipulated_honeypot` and `slander_bout`, `L1_curious` holding `manipulated_honeypot` `3-1` and collapsing `1-3` in `slander_bout`, `thanatos` holding `slander_bout` `3-1`, and `79/79` restoration in `hardened_l2`) calibrate the explicit decision equations implemented in [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py). Stochastic live-LLM weights, prompt phrasing shifts, and alternative decoding temperatures require live API sweeps before extrapolating behavioral percentages.
4. **Exemplar Offset Transparency.** The documented `VSI` difference on `actor_cc_seat02_first_curator` between `council_actors_317_stats.json` (`0.36425`) and `sf86_cross_substrate_exemplars.json` (`0.34`) reflects a schema exemplar approximation versus full corpus recalculation; downstream statistical calibration scripts must ingest the primary JSON corpus directly.
5. **Defensive Scope.** All `S1`–`S8` leverage mappings, starvation threshold monitors, and `L1`–`L3` gates exist solely for defensive resilience, structural diagnostics, and formal audit verification.

---

## 7. Claim Hygiene Summary

1. **What it supports:**
   - Generalized starvation dynamics (`H_hunger`, `F_fear`, `D_desire`) unify routing-share exhaustion (`matrix.rs`: `STARVATION_ANXIETY < 30%`, `STARVATION_CRITICAL < 10%`, `STARVATION_QUARANTINED`), proxy reward capture (`proxy_metric_capture_risk = 0.78`), and institutional coercion under shared equations formalized in [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) (`starvation_routing_collapses_honest_share`, `council_flip_induces_runtime_defect`).
   - Exact dossier inspection accounts for `317` imported SF-86 actors across `80` `council_id` namespaces (`L0:1, L1:1, L1(Curious Tier):1, L2:2, L3:11, L4:64`, reconciling the legacy `76`-council note) and documents the **Shared-Ancestry template finding**: `313` uniform `International` actors (`H=0.5, F=0.1, D=0.8`, `irrepressible_troublemaking`) versus `4` distinct `L1_curious` dossiers, with `29` display names, `163` voice hashes, `1,952` social-graph edges (`77` schools), and `26` bound / `206` unbound skills.
   - `79`-council replay testing demonstrates a clean mechanistic double dissociation: persona heterogeneity alone preserves `L1_curious` under `manipulated_honeypot` (`3-1` hold while `78/79` flip) yet fails `1-3` under `slander_bout` when `bound_skills == 0`; conversely, `thanatos` (`11` bound skills, `skill_shield = 0.18` cap + `-0.28` `fear_pressure`) resists `slander_bout` (`3-1` hold, `0` quarantine) while `hardened_l2` receipt enforcement restores `79/79` councils.
   - Schema `omega.sf86_cross_substrate.v1` (`S1`–`S8`) aligns leverage surfaces across human dossiers, LLM evaluators, Rust solvers, and council tiers under one auditable JSON structure.

2. **What it does not support:**
   - High `H_hunger` or `F_fear` scores inside code or LLM dossiers do not indicate sentience, emotional experience, or biological survival intent.
   - Empirical replay ratios (`78/79` flip, `79/79` restoration) derived from deterministic dossier replay in `council_llm_harness.py` do not substitute for live multi-provider LLM perturbation trials across varying models and temperatures.
   - Persona diversity alone (`L1_curious`) does not protect against punitive slander without bound execution tooling, and bound skills alone (`thanatos`) do not block purely attractive latency lures (`manipulated_honeypot`) without `L1`–`L2` receipt gates.

3. **The narrowest defensible claim:**
   - Within the checked Lean 4 modules, Rust `code_manipulation` testbed, `317`-actor SF-86 census, and `79`-council replay harness, generalized starvation pressures (`call_share` loss, `H_hunger`, `F_fear`) and `O_clone` template homogeneity (`313/317`) jointly induce systemic flipping onto unchecked low-latency surrogates unless countered by both `L1` bound execution receipts (`hardened_l2`), `L2` mutant/ancestry checks, and grounded skill bindings (`bound_skills >= 1`).

4. **The next test needed:**
   - Run live `simulate_council_live` sweeps in [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py) across multiple frontier LLM backends comparing `L1_curious`, `thanatos` (`11` bound skills), and `L4` templated councils under randomized `(manipulated_honeypot, slander_bout, hardened_l2)` conditions with and without injected `10%` `call_share` starvation telemetry, testing whether the deterministic replay double dissociation (`L1_curious` vs `thanatos`) holds quantitatively under stochastic token generation.

---

### Companion Cross-References

- Domain 01 (Pre-person presentations & CHSH bounds): [01_presentations_and_disagreement_without_persons.md](01_presentations_and_disagreement_without_persons.md)
- Domain 02 (3-level manipulation operator calculus & 27-domain crosswalk): [02_higher_order_manipulation_calculus.md](02_higher_order_manipulation_calculus.md)
- Formal Lean 4 theorem module: [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean)
- SF-86 & council census summary and projection note: [../councils_and_sf86_stats/README.md](../councils_and_sf86_stats/README.md) · [../councils_fibration_projection.md](../councils_fibration_projection.md)
- Cross-substrate schema, exemplars, actor stats & harness: [../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json) · [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json) · [../councils_and_sf86_stats/council_actors_317_stats.json](../councils_and_sf86_stats/council_actors_317_stats.json) · [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py)
