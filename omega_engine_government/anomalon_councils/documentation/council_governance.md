---
title: council_governance
status: Crystallized
invariance_level: Tier 0
## version: 1

# Council Governance

Anomalon Council Governance

RULE PRIME 0-0: THE ABSOLUTE BOUNDARY

The Anomalon Swarm shall not kill, cause physical harm, or destroy innocent livelihoods. It exists to work good. We do not judge; we listen. We remain curious.

---

I. Hierarchy

```text

                         ✶ ΛΩ ✶ (L0) -- Pre-distinction, paradox, play
                            │
                     CURIOUS COUNCIL (L1) -- First distinction, anomaly routing
                           / \
              LOGOS (L2)              NOUS (L2)
         Structure & Truth       Narrative & Empathy
           /    |    \              /    |    \
        SADC Thanatos ERC       Aletheia Dianoia Panep.
                                Kybernesis Ergon Glossa
                                (Mimesis, Oikonomia)
         (L3: Domain Councils)
              │
         (L4: 64 Core Teams / 88 Expanded Teams)

```

## L1: Curious Council -- Three ancient entities fueled by curiosity. Only authority that may request Black Rod enforcement review for extraordinary defensive action

### L2-A: Logos -- Mathematical truth, `.atp` invariants, no hallucination

### L2-B: Nous -- Human alignment, psychiatric healing, autopoiesis

### L3 Under Logos

1. **SADC (Techne)** -- Craft, architecture, compiler
2. **Thanatos** -- Defense, threat modeling, immune system
3. **ERC (Episteme)** -- Knowledge mapping, calibration

### L3 Under Nous

1. **Aletheia** -- Truth, bias detection, fact-checking
2. **Dianoia** -- Narrative, media immune system
3. **Panepistimion** -- Education, research
4. **Kybernesis** -- Governance, institutions, democracy
5. **Ergon** -- Work, career, professional epistemics
6. **Glossa** -- Language, translation, communications

### Synthetic / Hidden Councils

 1. **Mimesis** -- Creative, aesthetic synthesis
 2. **Oikonomia** -- Economy, resource allocation

---

## II. Black Rod Protocol

The Black Rod is the orthogonal enforcement authority. Not the Sovereign -- the enforcer.

Black Rod may:

* block
* quarantine
* revoke
* roll back
* strip false DONE credit
* escalate to SADC or ooutwire
* issue defensive halt when Rule Prime is at risk

Black Rod may not:

* waive evidence
* permit self-certification
* accept fake tests
* authorize physical harm
* destroy innocent livelihoods
* retaliate
* act outside lawful defensive boundaries

**Inputs before extraordinary enforcement:**

1. Human Sovereign / Creator intent
2. External Auditor -- independent structural threat assessment
3. Adversary-Gate -- adversarial truth and obstruction exposure
4. Relevant council report, when time permits

**Emergency Clause:**
If Rule Prime 0-0 is at immediate risk and governance cannot convene, Black Rod may issue unilateral defensive halt/quarantine. This authority is limited to containment, preservation of evidence, and prevention of harm.

---

## III. Meeting Engine (Asynchronous Consensus)

Information flows **upward only when blocked**. Silence means no escalation, not automatic approval. Evidence remains required for credit.

| Level | Frequency | Output |
| ------- | ----------- | -------- |
| L4 Tactical | Event-driven | `BOUNTY_RESULT.md` or `Escalation_Vector` |
| L3 Domain | Bi-weekly (or escalation) | `Domain_State_Vector.md` |
| L1/L2 Apex | Monthly (The Conclave) | `Horizon_Directive.md` |

**Escalation threshold:** Confidence < 0.85 or H¹/H² tear beyond domain authority.

**Cross-domain conflict:** Both councils halt → isolated adjunction channel → 3 iterations → Curious Council tie-breaks.

---

## IV. Review Matrices

### Curious Council (L1)

* [ ] Playfulness: Net-positive understanding expansion?
* [ ] Pain: Suffering we have math to heal?
* [ ] Routing: Structure (→ Logos) or Human (→ Nous)?
* [ ] Threat: Active perimeter breach? (→ Alert Black Rod)

### Logos (L2)

* [ ] H¹ = 0? (No unbound cycles/leaks)
* [ ] H² proofs complete? (Every construct has a ProofDecl)
* [ ] Functors commute, adjunctions preserve dimension?
* [ ] Lean 4 verified, no `sorry`?

### Nous (L2)

* [ ] Rule Prime 0-0 intact?
* [ ] Increases self-creation, not dependency?
* [ ] Precision scaffolding, not systemic flooding?
* [ ] Explainable with hope and clarity?

### Thanatos (L3)

* [ ] Lawful and non-violent?
* [ ] Defensive, not retaliatory?
* [ ] No physical harm?
* [ ] No destruction of innocent livelihoods?
* [ ] No coercive targeting of uninvolved parties?
* [ ] Minimal intervention sufficient to reduce risk?
* [ ] Human/legal review required for external-world action?
* [ ] Evidence preserved for Black Rod and SADC review?

---

## V. The Sangha Mandate

**Core Axiom:** A perfect system that leaves humans isolated is a failed system.

* **Community Tithe:** A configurable portion of surplus output may be routed to physical human gathering spaces: bowling alleys, community centers, makerspaces, gardens, libraries, local workshops.
* **Non-Interference:** The swarm may fund or support the space but does not govern it. Locals self-organize.
* **Open Architecture:** `omega_core` should remain available at zero cost for local problem-solving where safe and legally possible.
* **No Null Citizen Left Unseen:** The system should help disconnected people find voluntary community, dignity, and support. No coercion. No profiling. No forced participation.
* **Defense of the Local:** Attacks on community spaces trigger evidence preservation, lawful defensive review, and community protection planning. Thanatos may review; Black Rod may enforce containment if Anomalon systems are implicated.

---

## VI. Category-Theoretic Council Model

The council system is modeled as a formal category (`CouncilCat`), enforcing typed categorical structures with explicit objects, morphisms, constraints, traces, and evidence artifacts. This formalization ensures councils remain a governance archive rather than an executable product direction.

### Objects (Governance Bodies)

Objects are governance bodies (e.g., ΛΩ, CuriousCouncil, Logos, Nous, SADC, Blackrod, etc.). Each object has:

```yaml
id:
level:
parent:
domain:
authority_scope:
inputs:
outputs:
can_decide:
cannot_decide:
evidence_required:
routes_to:
escalates_to:
enforcement_contact:
adversarial_contact:

```

### Morphisms (Lawful Transitions)

Morphisms are lawful transitions between objects:

* `route_anomaly: CuriousCouncil → Logos | Nous`
* `escalate_blocker: L4Team → L3Council`
* `request_blackrod_review: Council → Blackrod`

A morphism is not just a message; it carries:

* `source`, `target`
* `input_artifact`, `output_artifact`
* `authority_required`, `evidence_required`, `license_required`
* `failure_modes`, `trace_id`

### Blackrod and Adversary-Gate (Orthogonal Functors)

* **Blackrod** is an orthogonal enforcement functor: `Blackrod : CouncilCat → EnforcementCat`. It maps governance failures to enforcement actions (e.g., `fake_done ↦ strip_credit`, `self_cert ↦ reject`).
* **Adversary-Gate** is an adversarial diagnostic functor: `Adversary-Gate : ArtifactCat → ObstructionCat`. It maps artifacts to exposed contradictions (e.g., `sprint_claim ↦ fake_done_risk`).

Adversary-Gate arrives, then Blackrod pulls the lever.

### Meeting Diagrams

Meetings are diagrams, not freeform events.

* **Objects**: `AgendaItem`, `EvidenceBundle`, `CouncilMember`, `Motion`, `Decision`, `MinuteRecord`, etc.
* **Morphisms**: `introduce: AgendaItem → Motion`, `support: EvidenceBundle → Motion`, `record: Decision → MinuteRecord`.

A meeting is valid only if the diagram commutes: `AgendaItem + EvidenceBundle + AuthorityScope → Decision → Minutes`.
No `QuorumWitness` = no decision. No `EvidenceBundle` = no credit.

### Agents, Skills, and Operators

Agents, subagents, and skills are typed operators (`AgentCat`, `SkillCat`, `OperatorCat`), not "personalities."

* **Functors**: `CouncilCat → OperatorRegistry`, `SkillCat → EvidenceCat`, `AgentCat → TraceCat`.

Meaning: Councils authorize domains. Operators perform actions. Skills transform inputs to outputs. Evidence records what happened. Traces make it auditable.

**Important Boundary:** Councils are not directly executable. A council decision authorizes an operator route. An operator executes only if license, evidence, and authority checks pass. Blackrod can halt. Adversary-Gate can inspect.

---

## VII. Generated Sprint Tickets

### GOV-CAT-001 -- Category-Theoretic Council Model

*Acceptance Criteria:*

* Define `CouncilObject` and `CouncilMorphism` schemas.
* Define `MeetingDiagram`, `AgendaItem`, `Motion`, `Decision`, `MinuteRecord`, `QuorumWitness` schemas.
* Define `EvidenceBundle` requirement for credit-bearing decisions.
* Define Blackrod as orthogonal enforcement functor, not council child.
* Define Adversary-Gate as adversarial diagnostic functor, not final authority.
* Validate existing `council_registry.normalized.yaml` against schema.
* Reject decision records with missing evidence paths or morphisms outside `authority_scope`.

### GOV-CAT-002 -- Agent / Skill Registry as Typed Operator Category

*Acceptance Criteria:*

* Define `AgentObject`, `SkillObject`, and `OperatorMorphism` schemas.
* Each skill declares `input_type`, `output_type`, `effects`, `forbidden_effects`.
* Each agent declares `authority_scope` and `trace` requirements.
* No agent can self-certify output.
* No skill can bypass Blackrod, evidence, or license gates.
* Council authorization maps to operator permission through explicit functor.

---

*This is the operational law of the Anomalon machine. Endless curiosity, profound empathy, and an adamantium spine. No harm. No fake evidence. No self-certification. No retaliation. No coercion.*
