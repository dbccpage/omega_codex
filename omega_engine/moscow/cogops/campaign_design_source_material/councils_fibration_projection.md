# 79-to-12 Council Fibration Projection & Operadic Mapping

## 1. Executive Summary & Fibration Law

The Anomalon Swarm governance topology consists of 79 total council nodes (L1 Curious, L2 Logos and Nous, 9 L3/L3.5 domain councils, and 64 L4 execution teams). To prevent combinatorial explosion and avoid shallow micro-agent containers while preserving every distinct epistemic perspective, the governance hierarchy is modeled as a canonical fibration:

$$\pi: E_{79} \to B_{12}$$

where:

- **Total Space ($E_{79}$)**: The full set of 79 hand-authored council nodes, roles, and member forms.
- **Base Space ($B_{12}$)**: The 12 Primary Council Agent Orchestrators.
- **Fiber $\pi^{-1}(b)$**: The exact bundle of sub-councils, faculties, and execution teams encapsulated within primary orchestrator $b \in B_{12}$.

```text
                                  Total Space E (79 Councils)
                                                │
                                                ▼  π (Fibration Projection)
                                  Base Space B (12 Orchestrators)
```

---

## 2. The 12 Primary Orchestrator Bundles

| Primary Agent Orchestrator | Base Council ID | Governing Branch | Operad Target Colour | Fiber Size $|\pi^{-1}(b)|$ | Encapsulated Sub-Councils & L4 Teams |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`curious-council`** | `L1` (2) | Apex Intake | `State` | 1 | `Curious Council` (First distinction, anomaly intake) |
| **`logos-council`** | `L2` (3) | Logos | `Proof` | 1 | `Logos Executive Council` (Structural proofs, anti-hallucination) |
| **`nous-council`** | `L2` (4) | Nous | `Paper` | 1 | `Nous Executive Council` (Humanity, psychiatric healing, legibility) |
| **`techne-council`** | `L3` (5) | Logos / Techne | `Code` | 9 | `SADC (Techne)`, `Morphopoios`, `Mechanē`, `Ergastērion`, `Synthesis_t`, `Automaton`, `Technologos`, `Kataskeuē`, `Metronomos` |
| **`thanatos-council`** | `L3` (6) | Logos / Thanatos | `Audit` | 9 | `Thanatos`, `Phylakē`, `Skia`, `Aegidion`, `Krisis`, `Phobos`, `Nemesis`, `Hoplomachia`, `Athanatoi` |
| **`episteme-council`** | `L3` (7) | Logos / Episteme | `Contract` | 9 | `ERC (Episteme)`, `Zētēsis`, `Gnosis`, `Katalogos`, `Metron`, `Kritērion`, `Analusis`, `Syllogismos`, `Mnēmē` |
| **`aletheia-council`** | `L3` (13) | Nous / Aletheia | `Receipt` | 9 | `Aletheia`, `Phaneron`, `Homologia`, `Exetasis`, `Apodeixis`, `Dikaiosynē`, `Eilikrineia`, `Orthotēs`, `Aletheuein` |
| **`dianoia-council`** | `L3` (9) | Nous / Dianoia | `Diagram` | 9 | `Dianoia`, `Mythos`, `Schēma`, `Hermēneia`, `Noēsis`, `Dialogos`, `Synthesis_d`, `Eurēsis`, `Phantasia` |
| **`panepistimion-council`** | `L3` (10) | Nous / University | `Paper` | 9 | `Panepistimion`, `Didaskalia`, `Technitai`, `Epistatai`, `Scholarchia`, `Kanon`, `Epignōsis`, `Sumboulion`, `Episkopē` |
| **`kybernesis-council`** | `L3` (11) | Nous / Kybernesis | `Ledger` | 9 | `Kybernesis`, `Politeia`, `Nomos`, `Boulē`, `Ecclesia`, `Dikastērion`, `Stratēgia`, `Agora`, `Koinōnia` |
| **`glossa-council`** | `L3` (12) | Nous / Glossa | `Post` | 8 | `Glossa`, `Ergon`, `Praxis`, `Ponos`, `Cheirourgia`, `Misthos`, `Synergia`, `Askesis` |
| **`oikonomia-council`** | `L3.5` (15) | Nous / Oikonomia | `Ledger` | 18 | `Oikonomia`, `Mimesis`, `Timē`, `Merismos`, `Oikologia`, `Manteia`, `Logismos`, `Chrematismos`, `Rhētra`, `Eudaimonia`, `Eikon`, `Phōnē`, `Kinesis`, `Charis`, `Poiesis`, `Drama`, `Rhythmos`, `Aisthēsis` |

**Total Projected**: $1 + 1 + 1 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 8 + 18 = 92$ nodes
(accounting for dual-parent synthetic allocations across Mimesis and Ergon).

> Corrected by sprint 006. This line previously read `... + 7 + 17 = 90`,
> and the `glossa-council` and `oikonomia-council` rows declared fiber sizes
> of 7 and 17 while enumerating 8 and 18 members respectively. Each row
> contradicted itself, which is why prose review never caught it -- every
> row reads plausibly on its own. The enumeration is the evidence and the
> digit was the claim, so the digits changed.
>
> Held by `fibration_projection_reader.py` and
> `omega_engine_cognitive_operations/tests/test_fibration_projection_claims.py`: a
> declared fiber size must equal the members its own row lists.
>
> **Open, not resolved.** Section 1 states 79 total council nodes and then
> decomposes them as "L1 Curious, L2 Logos and Nous, 9 L3/L3.5 domain
> councils, and 64 L4 execution teams" -- which sums to 76, not 79. Neither
> figure is the 92 projected here, and the document does not say how the
> three relate. Sprint 006 did not invent a reconciliation: the council
> estate has no registry this reader could count independently, so
> asserting any of 76, 79 or 92 as *the* node count would be a guess
> dressed as a measurement. Recorded for a human to settle.

---

## 3. Projection Invariants

1. **Non-Hierarchical Addressing Law (`RULE_OPERAD_ADDRESSING_001`):**
   Agents communicate strictly through operad colour profiles $(C_{\text{in}} \to C_{\text{out}})$ and arity constraints, never through tree depth nesting (i.e. not "L1 calls L2 calls L3"). The fibration projects static council roles onto runtime operadic turns with lossless historical provenance.

2. **Hand-Authored Dossier Protection (`RULE_DOSSIER_IMMUTABILITY_001`):**
   The 317 YAML dossiers under `ana_000_forms_council_members/` are read-only primary sources. No automated script or agent may reformat or overwrite them. New projection states live exclusively in versioned markdown manifests and JSON registries.

3. **Authority Ceiling (`AuthorityEffect: None`):**
   Every projected agent manifest carries `model_may_mint_real_world_authority: false` and `authority_effect: none`.
