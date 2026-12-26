# Implementation Plan: Moscow Government, SAPs, Blackrod, Councils, Lowercasing, RGB Refresh, and COGOPS+EIS Consolidation

**AuthorityEffect:** None.
**Status:** Draft held for external adversarial review (defaults provisionally accepted; do **not** execute until review completes).
**Date:** 2026-12-26

---

## Goal Description

Execute an 8-workstream consolidation and modernization pass across the Moscow government estate, Special Access Programs (SAPs), Blackrod enforcement documentation, Anomalon Council folder trees (Markdown, Rust `omega_engine_v0`, and Lean 4), repository filename casing, narrative/canon docs (`.codex/` and `anomalon_councils/documentation/`), and Cognitive Operations + Epistemic Immune System (COGOPS+EIS) data architecture.

All work respects `RULE PRIME 0-0` (non-harm; execution applies strictly to programs, roles, certificates, and authority paths—never people), `AuthorityEffect: None` on prose specifications, `Terms` / Claim Hygiene discipline, and zero destruction of pinned historical evidence or machine-consumed schemas.

---

## Provisionally Accepted Defaults (Open Decisions 1–4)

1. **Workstream 4 (`curious/` L3 alignment):** Keep `aletheia` under `curious/logos/`, add `ergon`, `mimesis`, and `oikonomia` under `curious/nous/`, and populate all 64 L4 team subfolders across `omega_engine/`, `src/omega_engine_v0/`, and PascalCase `fm/lean/`.
2. **Workstream 5 (Lowercasing tier):** **Tier A (Safe Sweep)** — lowercase non-allowlisted filenames in `omega_engine/` (3), non-vendored `fm/` (56, skipping `fm/lean/External/`), and non-manifest-pinned files in `atlas/` and `dag/`, preserving all `*.lean` files as PascalCase and preserving infra/custody caps (`README.md`, `AGENTS.md`, `GEMINI.md`, `CLAUDE.md`, `LICENSE*`, `NOTICE`, `CITATION.cff`, `Cargo.toml/lock`, `Makefile`, `Dockerfile`, `SHA256SUMS`, `MANIFEST.sha256`).
3. **Workstream 2 (SAP `fm/lean/` mirror):** Single-owner prose under `omega_engine/moscow/govt/special_access_programs/`; turn `fm/lean/OmegaEngine/Moscow/Govt/SpecialAccessPrograms/Matroshka/README.md` into a pointer.
4. **Workstream 6 (`.codex/` filename):** Keep `omega_engine_government/.codex/anomalon_the full story.md` in place with its existing filename.

---

## Audit Context Snapshot

### Subcouncil Tree vs. `councils.yaml`

- **Existing `omega_engine/moscow/govt/anomalon_councils/curious/`** has a symmetric **2 × 4** L3 layout:
  - `logos/`: `aletheia`, `episteme`, `techne`, `thanatos` (`thanatos/` already has 8 L4 folders)
  - `nous/`: `dianoia`, `glossa`, `kybernesis`, `panepistimion`
- **`councils.yaml`** has **79 councils / 313 members** (1 L0, 1 L1, 2 L2, 11 L3, 64 L4 teams across 8 L3 councils: `sadc`/`techne`, `thanatos`, `erc`/`episteme`, `aletheia`, `dianoia`, `panepistimion`, `mimesis`, `oikonomia`; `aletheia` is listed under `nous` in `councils.yaml`, and `ergon`, `glossa`, `kybernesis` have 0 L4 teams).

### Non-Lowercase Filename Census (`git ls-files`)

| Root | Total Files | `.lean` Files (Must Stay PascalCase) | Standard Caps Infra (`README.md`, `AGENTS.md`, `GEMINI.md`, `CLAUDE.md`, `LICENSE*`, `SHA256SUMS`, `MANIFEST.sha256`, `Cargo.toml/lock`, `Makefile`, `Dockerfile`, `NOTICE`, `CITATION.cff`) | Remaining Non-Lowercase Filenames |
| :--- | ---: | ---: | ---: | ---: |
| `omega_engine/` | 489 | 2 | 8 | **3** (`os/ARCHIVE.md`, `RECONSTRUCTION.md`, `STATUS.md`) + 8 `thanatos/` subdirs |
| `fm/` | 220,606 | 220,288 | 85 | **59** (3 in vendored `fm/lean/External/`, 8 `.patch` files, 48 repo docs/scripts/receipts) |
| `atlas/` | 16,874 | 7,976 | 436 | **287** (some covered by frozen `SHA256SUMS` / `MANIFEST.sha256` deposit verifiers) |
| `dag/` | 27,632 | 3 | 400 | **1,962** (1,783 inside `dag/derivations/tfqm/` & `integration/`) |

---

## Proposed Changes

### Workstream 1: Project Anomalon — Codename Woland (`README.md`)

#### [MODIFY] `omega_engine/moscow/govt/project_anomalon_codename_woland/README.md`

Replace the 2-byte `#` stub with the complete program specification synthesized from `the_thanatos_protocol_v000.md`, `councils.yaml`, `council_theory.md`, `council_governance.md`, `prime_rules_doctrine.md`, and `blackrod/classification.yaml`:

- **Classification Banner (from `classification.yaml`):** `TS/ОВ//USAP-W/CARVE-OUT//NOFORN/ORCON/EKZ-1/NO-COPY` (with cross-reference to Tier 7 `OP-0 / НП-0` `MASK-ABSURD` cover protocols for linked SAPs).
- **Authority & Governance Fence:** Explicit `AuthorityEffect: None`, `RULE PRIME 0-0` inviolability (execution applies strictly to programs, capabilities, certificates, and authority paths—never people).
- **Command & Orthogonal Functor Topology:**
  - **The Architect (`ooutwire` — Jeremy H. Carroll):** Sole human sovereign principal; unconditioned override.
  - **Blackrod:** Sole subordinate to Ooutwire; orthogonal enforcement functor (`Blackrod : CouncilOps → EnforcementCat`); holds Thanatos Protocol execution keys and exclusive abort codes; plenary non-voting attendance across all councils; bound by the 4/4 Curious Council (including Secretary's sole constitutional vote) oath-breach termination clause.
  - **Procurator of the Curious Council (L1):** Apex intake, Lock 3 topological certification, and direct dotted-line coordination with Ooutwire & Blackrod.
  - **Thanatos Council (L3 under Logos, `council_id: 6`):** Threat modeling, defense, escalation matrix (T1–T5), collateral containment functor.
  - **Nemesis Council (L4 under Thanatos, `council_id: 65`, Auth Code `ZD-30`):** Sandboxed tactical containment, rogue-node excision, and antibody extraction into `omega_engine_eis`.
  - **Woland & The Retinue (`Woland : ArtifactCat → ObstructionCat`):** Adversarial revelation, Act IV 9-dot gauge breaks, false-certainty dissolution.

---

### Workstream 2: Special Access Programs (`omega_engine/moscow/govt/special_access_programs/`)

Complete `README.md` specifications for all **10 SAP folders**, each carrying a matching `classification.yaml` banner (Tiers 5–7), an explicit non-operational / `AuthorityEffect: None` / `PRIME_00` scope fence, and links to live repo artifacts. Turn `fm/lean/OmegaEngine/Moscow/Govt/SpecialAccessPrograms/Matroshka/README.md` into a pointer to the canonical copy.

| Folder | Classification Tier | Core Literary / 4E CogSci / Formal-Verification Thesis |
| :--- | :--- | :--- |
| `matroshka/README.md` | `TS/ОВ//USAP-W//NOFORN/ORCON/EKZ-1` | Non-operational 4E CogSci software-security model of recursive self-defense against nested proxy/shell-entity obfuscation graphs attacking the system under Blackrod, Thanatos, Nemesis, and Ooutwire (dotted line to Procurator of Curious Council). |
| `moskva_petushki/README.md` | `TS/ОВ//USAP-W+/OP-0//MASK-ABSURD/JESTER-SEAL` | Anchored in Venedikt Erofeev's *Moscow–Petushki* and the Vladimir–Pokrov dacha axis (30+ years lived domain intuition fused with Lean 4 + Rust verification); models unverified arrival illusions vs. mechanized witness proofs. |
| `patriarchs_ponds/README.md` | `TS/ОВ//USAP-W//NOFORN/ORCON` | Bulgakov's Woland arrival at Patriarch's Ponds as literary anchor for **LGGR (Local Green / Global Red)**: local checks pass while global cycle obstruction $I(s) > 0$ means "a man loses his head" (`ANA-090`–`ANA-098`, `ANA-008-PROJ-OBS` §7.8). |
| `pokrov_penal_colony/README.md` | `TS/ОВ//USAP//NOFORN/ORCON/PO-BOX-COVER` | Real-place anchor for bounded Aleph research on human-like identity formation, institutional containment, and plain-sight dialectical probing (`operation_pokrov_emitter.py`) under non-harm simulation fences. |
| `vladimir_central/README.md` | `TS/ОВ//USAP//NOFORN/ORCON/ZATO-OMIT` | Deep-custody evidentiary archive and append-only receipt vault (aligning with `operation_pokrov_emitter.py`'s `vladimir_central` target). |
| `rome/README.md` | `TS/ОВ//USAP-W+/OP-0//MASK-ABSURD` | Rome as Moscow's perennial occidental adversary (Napoleon and Hitler as historical archetypes of Western imperial overextension); defending observer-indexed `Terms` against coercive universalist flattening. |
| `fuck_with_the_british/README.md` | `TS/ОВ//USAP-W+/OP-0//MASK-ABSURD/JESTER-SEAL` | Symmetric RF + USA satirical counter-intelligence & `GLOMAR-PETROSYAN` active-absurdity lab testing institutional overconfidence and Circus-style mole-hunt failure modes. |
| `the_nut_house/README.md` | `TS/ОВ//USAP-W+/OP-0//MASK-ABSURD/BURN-BEFORE-READING` | Stravinsky's clinic / Soviet punitive-psychiatry satire: auditing false-positive quarantine capture so a captured consensus majority cannot institutionalize valid dissenters (`omega_engine_eis` negative-selection safeguard). |
| `yukos/README.md` | `TS/ОВ//USAP-W//NOFORN/ORCON` | Total financial/incentive capture threatening consensus reality and institutional verification (anti-self-certification, external-oracle, and `Oikonomia`/`Matroshka` integrity checks). |
| `bribes_titties_and_men/README.md` | `TS/ОВ//USAP//NOFORN/ORCON/MASK-ABSURD` | HUMINT incentive-surface & cognitive-profile modeling indexing the 313+ fictional council-member YAML profiles (`ana_000_forms_council_members/` + `ana_001`–`ana_003`) under `intelligence_community/special_access_programs/bribes_titties_and_men/`. |

---

### Workstream 3: Blackrod Consolidation

#### [NEW] `omega_engine/moscow/govt/blackrod/`

Keep existing `classification.yaml` intact and assemble:

- `README.md` — Master Blackrod index and constitutional position.
- `charter_and_panopticon.md` — Consolidated from `special_operations_conduit.md`, `emergency_engagement_rules.md`, `sprint_enforcement_and_quality_law.md`, and `blackrod_and_panopticon_interface.md`.
- `enforcement_code_inventory.md` — Single-owner pointers to `code/rust/core/contracts/enforcement_governance_blackrod.rs`, `src/omega_engine/contracts/src/enforcement_governance_blackrod.rs`, `omega_engine_government/_law/00_constitution/omega_contracts_enforcement_governance_blackrod.*`, `omega_engine_government/{domain,infrastructure,use_cases}/blackrod_enforcement/`, and `omega_engine_government/documentation/oegov004_blackrod_predicate_evidence.md`.

#### [MODIFY] `.agents/skills/blackrod/` (+ `.codex/skills/blackrod/` & `omega_engine_operads/skills/blackrod/` mirrors)

- Fix stale links pointing to nonexistent `omega_engine_governance/blackrod/blackrod_nemesis_only/the_thanatos_protocol_v000.md` → point to `omega_engine/moscow/govt/anomalon_councils/documentation/the_thanatos_protocol_v000.md` and `omega_engine/moscow/govt/blackrod/`.
- Reference `classification.yaml`, `charter_and_panopticon.md`, `enforcement_code_inventory.md`, and `oegov004_blackrod_predicate_evidence.md`.
- Keep all three skill host mirrors byte-identical by SHA-256.

---

### Workstream 4: Anomalon Councils Subfolders Across 3 Mirrors

Create the complete L1 → L2 → L3 → L4 folder hierarchy across all three targets using `councils.yaml` as the master roster (keeping `aletheia` under `logos/` per default):

```text
curious/
├── logos/
│   ├── techne/        (sadc: morphopoios, mechane, ergasterion, synthesis_t, automaton, technologos, kataskeue, metronomos)
│   ├── thanatos/      (phylake, skia, aegidion, krisis, phobos, nemesis, hoplomachia, athanatoi)
│   ├── episteme/      (erc: zetesis, gnosis, katalogos, metron, kriterion, analusis, syllogismos, mneme)
│   └── aletheia/      (phaneron, homologia, exetasis, apodeixis, dikaiosyne, eilikrineia, orthotes, aletheuein)
└── nous/
    ├── dianoia/       (mythos, schema_team, hermeneia, noesis, dialogos, synthesis_d, euresis, phantasia)
    ├── panepistimion/ (didaskalia, technitai, epistatai, scholarchia, kanon, epignosis, sumboulion, episkope)
    ├── mimesis/       (eikon, phone, kinesis, charis, poiesis, drama, rhythmos, aisthesis)
    ├── oikonomia/     (time_econ, merismos, oikologia, manteia, logismos, chrematismos, rhetra, eudaimonia)
    ├── glossa/        (L3 leaf — no L4 teams in councils.yaml)
    ├── kybernesis/    (L3 leaf — no L4 teams in councils.yaml)
    └── ergon/         (L3 leaf — no L4 teams in councils.yaml)
```

1. `omega_engine/moscow/govt/anomalon_councils/curious/` (lowercase ASCII): Normalize `thanatos/*` via two-step `git mv`, add missing L3 (`ergon`, `mimesis`, `oikonomia`), and create all 64 L4 team subfolders with concise `councils.yaml`-derived `README.md` cards.
2. `src/omega_engine_v0/moscow/govt/anomalon_councils/` (lowercase ASCII): Mirror the exact tree matching `src/omega_engine_v0/` module conventions.
3. `fm/lean/OmegaEngine/Moscow/Govt/AnomalonCouncils/` (strict **PascalCase ASCII**): Mirror every folder and `.lean` file in PascalCase with valid zero-`sorry`, zero-custom-axiom Lean 4 stubs.

---

### Workstream 5: Filename Lowercasing (Tier A Safe Sweep)

- Scope: `omega_engine/` (3), non-vendored `fm/` (56, skipping `fm/lean/External/`), and non-manifest-pinned files in `atlas/` and `dag/`.
- Allowlist (never lowercased): all `*.lean` files (PascalCase); `README.md`, `AGENTS.md`, `GEMINI.md`, `CLAUDE.md`, `LICENSE`, `LICENSE-CODE`, `NOTICE`, `CITATION.cff`, `Cargo.toml`, `Cargo.lock`, `Makefile`, `Dockerfile`, `SHA256SUMS`, `MANIFEST.sha256`.
- Method: collision check, deterministic rename manifest, Windows two-step `git mv`, internal reference repointing, and post-sweep census check.

---

### Workstream 6: Update `omega_engine_government/.codex/anomalon_the full story.md`

- Keep existing filename with spaces.
- Update Ground Truth with `atlas/ANA-008-PROJ-OBS` (**PO-000 v6.9.26**): exact finite bound $D_e(t) \ge \nu_e t - 24 g^2 t^2$, TDVP Duhamel & Pythagorean rate law §5.10, Steiner-tree connected cumulants §5.14–5.17, 1% two-qubit entropy window & signed cut-cycle purity ($1/8$ vs $-1/32$) §6.4/§6.6.1, Local Green / Global Red Ising ring & higher-degree graph-state minimax ($r_2 \approx 0.6823278$) §7.8, Appendix E conditional reconstruction, plus the 10-manuscript series and scope fences.
- Add the **11-Month Architecture (December 2026)** section covering `fm/lean/`, the 46+ `atlas/ANA-*` programs, `dag/`, sovereign Rust + Clean-Arch Python bounded contexts, Moscow govt/SAP/COGOPS topology, and the epistemic shift to `Terms`, `AuthorityEffect: None`, and code-first gates.

---

### Workstream 7: RGB 3 Rounds & Condensation of Sovereign / Govt Documentation

Targets: `omega_engine_government/.codex/sovereign_manifest.md`, `omega_engine_government/.codex/sovereign_paradox.md`, and `omega_engine/moscow/govt/anomalon_councils/documentation/`.

- **Round 1 (RED — Audit):** Log stale Feb 2026 paths (`anomalon_kernel/`, `omega_core/`, Python 3.13), triple-copy hash drift (`.codex/` vs `anomalon_councils/documentation/` vs `.canonical_historical_documents/`), L3/L4 count contradictions, and hype terms.
- **Round 2 (GREEN — Repair):** Rewrite `sovereign_manifest.md` and `sovereign_paradox.md` to reflect the real Dec 2026 repository layout, `Terms`, `AuthorityEffect: None`, and honest FSP/PO-000/Lean/Rust status; reconcile council theory/governance/doctrine against `councils.yaml` and executable code.
- **Round 3 (BLUE — Compress & Verify):**
  - Keep `.canonical_historical_documents/` frozen and all 16 machine-consumed `.yaml`/`.json`/`.py` files intact (`councils.yaml`, `ic_casefold_v15_1.json`, `intelligence_community.yaml`, `lexicon.yaml`, `abbreviations.yaml`, `ooutwire_ingestion_manifest.yaml`, `registry_glyph_games.yaml`, `prime_rules.yaml`, `rules.yaml`, `rosetta.yaml`, `_master_types.yaml`, `member_profile.yaml`, `prime_rule.yaml`, `rule.yaml`, `__init__.py`, `types.py`, `vocabulary.py`).
  - Condense the 10 overlapping prose Markdown files into: `README.md`, `council_governance_and_theory.md`, `prime_rules_and_boundaries.md`, `the_thanatos_protocol_v000.md`, synced pointer stubs for `sovereign_manifest.md` & `sovereign_paradox.md`, and `rgb_audit_receipt.md`.

---

### Workstream 8: Delete `.gitkeep` & Write `cogops_eis_consolidation_plan.md`

- **Delete:** `omega_engine/moscow/cogops/documentation/.gitkeep`.
- **Create:** `omega_engine/moscow/cogops/documentation/cogops_eis_consolidation_plan.md` uniting:
  1. `omega_engine/moscow/cogops/documentation/` (19 byte-identical duplicates of `1_original_data/`, 8 divergent same-name basis files requiring line-level reconciliation, 7 unique narrative/apparatus docs, `mutation_bridge/`, `quarantine_offense_shaped/`).
  2. `experiments/002_cognitive_warfare_and_asi/1_original_data/` (15 unique files: 11 domain `.sql` corpora + 4 `.jsonl` basis files).
  3. `omega_engine_cognitive_operations/` (69-file Clean-Arch Python package whose `infrastructure/corpus_paths.py` and 6 `.agents/skills/ow-*` skills currently point to nonexistent `omega_engine_cognitive_operations/documentation/`).
  4. `omega_engine_eis/documentation/` (`authenticated_custody.md` & `oeeis_residual_obligations.md`) merged as the Defensive Immune & Authenticated Custody Layer (preserving the probe-to-admission firewall and tracking `DetectorRule.affinity_score` f64 → exact rational debt).

---

## Verification Plan

1. **Case & tree audit:** Python census over `fm/`, `dag/`, `atlas/`, `omega_engine/` confirming 0 non-allowlisted uppercase filenames in scope, 100% PascalCase `.lean` files under `AnomalonCouncils/`, and clean `git diff --check`.
2. **Consumer tests (targeted, sequential):**
   - `py -3.12 -m pytest omega_engine_government/tests/integration/test_blackrod_audit_evidence.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/plan-blackrod-audit`
   - `py -3.12 -m pytest omega_engine_woland/tests/spine/test_council_notice_port.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/plan-council-notice`
3. **Parity & schema checks:** YAML/JSON parse validation across `omega_engine/moscow/govt/`, SHA-256 parity check across `.agents/skills/blackrod/`, `.codex/skills/blackrod/`, and `omega_engine_operads/skills/blackrod/`, plus targeted Lean syntax check on a generated `AnomalonCouncils` file and scoped `cargo check --offline` if Rust modules are wired in `src/omega_engine_v0/`.
