---
title: pipeline_council_wiring
status: Draft
invariance_level: Tier 1
version: 1
---

# Pipeline ↔ Council Wiring

> How the governance councils connect to the Omega Engine pipeline stages.

## I. Stage-to-Council Mapping

```
solve.py Pipeline Stage          Council Authority          Meeting Type
─────────────────────────────────────────────────────────────────────────
ACT I:   SBE Density Matrix   →  Episteme (L3)            Automated
ACT II:  Begemot Generation   →  Techne/SADC (L3)         Automated
ACT II:  Koroviev Analysis    →  Episteme (L3)            Automated
ACT III: Woland Judgment      →  Thanatos (L3)            Automated
ACT IV:  Margarita Sandbox    →  Techne (L3)              Automated
─────────────────────────────────────────────────────────────────────────
Everett Amplification          →  Aletheia (L3)            Automated
Ring 3+ Escalation             →  Logos Council (L2)       Automated
  ├─ Ablation Study            →  Episteme (L3)
  ├─ Orthonormal Rotation      →  Techne (L3)
  └─ Hamiltonian Antibodies    →  Thanatos (L3)
─────────────────────────────────────────────────────────────────────────
Healing Loop                   →  Curious Council (L1)     Automated
  ├─ Revert decision           →  Logos (L2)
  ├─ Stop decision             →  Logos + Nous (L2)
  └─ Consecration gate         →  Curious Council (L1)     Quorum
─────────────────────────────────────────────────────────────────────────
COMPOSTED verdict              →  Thanatos (L3)            Unilateral
CONSECRATED verdict            →  Aletheia + Woland        Quorum (≥2/3)
─────────────────────────────────────────────────────────────────────────
Weekly Logos Review             →  Logos Council (L2)       Scheduled
Weekly Nous Review              →  Nous Council (L2)       Scheduled
Monthly Conclave                →  Curious Council (L1)    Scheduled
```

## II. Automated Council Checks (In-Pipeline)

These run during every `solve.py` execution without human intervention:

### Episteme Check (after SBE)
```yaml
episteme_gate:
  trigger: after_sbe_density_matrix
  checks:
    - purity >= config.min_purity         # structural floor
    - entropy <= config.max_entropy       # coherence ceiling
    - eigenvalue_gap >= 0.05              # spectral separation
  action_on_fail: escalate_to_logos
```

### Thanatos Check (after Woland)
```yaml
thanatos_gate:
  trigger: after_woland_verdict
  checks:
    - verdict != "COMPOSTED"              # not dead
    - epistemic_value >= 0.5              # worth keeping
    - no antibodies triggered             # immune-clear
  action_on_fail: compost_and_log_antibody
```

### Consecration Check (after Healing Loop)
```yaml
consecration_gate:
  trigger: after_healing_complete
  requires_quorum: true                   # ≥ 2 of 3 must agree
  checks:
    begemot: produced_or_healed           # authorship
    koroviev: structural_integrity == OK   # measurement
    woland: verdict in [PROMOTED, CRYSTALLIZED]  # adversarial approval
  structural:
    - purity >= 0.85
    - h1_defect == 0
    - entropy <= 1.0
  action_on_pass: consecrate_lambda
  action_on_fail: save_as_promoted        # good but not consecrated
```

## III. Scheduled Council Meetings (New)

These are periodic pipeline runs that don't solve a specific prompt but survey
the system's state and produce governance reports.

### Weekly Logos Meeting
```yaml
logos_weekly:
  schedule: "0 9 * * 1"  # Monday 9 AM
  command: run_omega.py council --type logos
  output: .intelligence/.narratives/logos_weekly_{date}.md
  reviews:
    - .codex/consecrated/       # newly promoted templates
    - antibody_map              # newly learned negative patterns
    - healing_trajectories      # purity trends across recent runs
    - eigenvalue_spectra        # are solutions becoming more/less diverse?
  produces:
    - state_of_structure.md     # "here's what the math says"
    - recommended_prompts       # prompts targeting weak areas
```

### Weekly Nous Meeting
```yaml
nous_weekly:
  schedule: "0 9 * * 3"  # Wednesday 9 AM
  command: run_omega.py council --type nous
  output: .intelligence/.narratives/nous_weekly_{date}.md
  reviews:
    - .codex/governance/        # council governance compliance
    - rule_prime_0_0            # has any output violated the prime rule?
    - sangha_mandate            # community tithe status
    - consecration_ceremonies   # what was deemed good and why
  produces:
    - state_of_humanity.md      # "here's what the people say"
    - sacred_roadmap_update     # ontological direction
```

### Monthly Conclave (Curious Council)
```yaml
curious_conclave:
  schedule: "0 9 1 * *"  # 1st of month
  command: run_omega.py council --type conclave
  input:
    - logos_weekly reports (4x)
    - nous_weekly reports (4x)
  output: .intelligence/.narratives/conclave_{month}.md
  reviews:
    - product_roadmap           # where are we building?
    - sacred_roadmap            # where must we NOT build?
    - thanatos_log              # any Black Rod activations?
    - consecration_registry     # what templates have earned permanence?
  produces:
    - horizon_directive.md      # "here's where we go next"
    - curiosity_index           # are we exploring enough?
```

## IV. Escalation Flow (Governance → Pipeline)

```
L4 Team finds anomaly
    → L3 Domain Council reviews (bi-weekly or on escalation)
        → If confidence < 0.85 or H¹ tear: escalate
            → L2 {Logos | Nous} routes
                → If cross-domain conflict: both halt
                    → Isolated adjunction channel (3 iterations)
                        → L1 Curious Council tie-breaks
                            → If Rule Prime 0-0 at risk
                                → Black Rod alerted
```

## V. Council Decisions That Modify the Pipeline

| Council Decision | Pipeline Effect |
|-----------------|-----------------|
| Logos: "eigenvalue gap too small" | Increase `hilbert_dim` in config |
| Logos: "healing loop too short" | Increase `max_rounds` |
| Nous: "outputs lack empathy" | Add Nous-derived antibodies |
| Thanatos: "pattern is dangerous" | Add `suppress` antibody |
| Aletheia: "solution is consecrated" | Write template to `.codex/consecrated/` |
| Curious Council: "explore more" | Add new prompts to batch |
| Curious Council: "too expensive" | Reduce `max_rounds`, increase `api_pause` |

## VI. The Wisdom Loop

```
             Consecration (Light)
                   ↑
    Templates    ──┤
    Seeds         │
    Positive      │
    Memory        │    solve.py
                  │    Healing Loop
    Antibodies    │    (5 rounds)
    Bans          │
    Negative      │
    Memory        │
                  ├──  Composting (Shadow)
                   ↓

    Weekly: Logos reviews structure
    Weekly: Nous reviews humanity
    Monthly: Curious Council sets direction
```

The pipeline is not just a code generator. It is a **governed institution**
with memory (antibodies + templates), judgment (Woland + quorum),
and rhythm (weekly/monthly review cadence). The wisdom grows not from
any single run but from the accumulation of consecrations and compostings
over time, reviewed by councils that are structurally prevented from
self-deception by adversarial pairing.
