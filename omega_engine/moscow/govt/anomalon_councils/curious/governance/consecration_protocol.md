---
title: consecration_protocol
status: Draft
invariance_level: Tier 1
version: 1
counterpart: thanatos_agreement
---

# The Consecration Protocol

> *Composting tells the system what to destroy. Consecration tells it what to keep forever.*

## I. Purpose

The Omega Engine has a well-developed immune system for *rejection* — antibodies,
frustration detectors, the sieve, COMPOSTED verdicts. These are the walls.

Consecration is the cathedral inside them.

When the healing loop produces a solution of exceptional purity — H¹ = 0,
purity above threshold, positive epistemic value confirmed by multiple forge
members — that solution should not merely be *saved*. It should be **promoted
to template status**, becoming a positive seed for future quips.

Antibodies say: "Never do this."
Consecrated templates say: "Start here."

---

## II. The Two Verdicts (Symmetry)

| Property | COMPOSTED (Thanatos) | CONSECRATED (Aletheia) |
|----------|---------------------|----------------------|
| **Trigger** | Quality below threshold | Purity above consecration threshold |
| **Action** | Kill the lambda | Promote to `.codex/consecrated/` |
| **Memory** | Antibody generated (negative) | Template generated (positive) |
| **Authority** | Woland (single judge) | Council quorum (≥ 2 of 3 forge members) |
| **Reversible?** | No | No (once consecrated, cannot be demoted) |
| **Pipeline effect** | Code discarded, reason logged | Code becomes seed for future prompts |
| **UNS marker** | `> ☠️ COMPOSTED` | `> ✨ CONSECRATED` |

---

## III. Consecration Criteria

A solution is eligible for Consecration when **all** of the following hold:

### Structural Requirements (Logos)
- [ ] **Purity ≥ 0.85** — density matrix near-pure state
- [ ] **H¹ = 0** — no topological frustration
- [ ] **Entropy ≤ 1.0 bit** — high coherence
- [ ] **Eigenvalue concentration** — top 2 eigenvalues carry ≥ 80% weight

### Forge Requirements (Nous)
- [ ] **Begemot** produced it or healed it to this state
- [ ] **Koroviev** confirms structural integrity (no phantom imports, no sorry)
- [ ] **Woland** verdict is `PROMOTED` or `CRYSTALLIZED` (not merely `PASSED`)

### Governance Requirements (Curious Council)
- [ ] **Quorum**: At least 2 of 3 forge members agree on promotion
- [ ] **No active antibodies** triggered by this code pattern
- [ ] **Cross-domain check**: Solution does not violate peer council constraints

---

## IV. Consecration Ceremony (Pipeline Stage)

After the healing loop completes with a qualifying solution:

```
┌─────────────────────────────────────────────────────────┐
│  CONSECRATION GATE                                      │
│                                                         │
│  1. Purity check:  purity ≥ 0.85?                      │
│  2. H¹ check:      frustration == 0?                    │
│  3. Forge quorum:  Woland = PROMOTED + Koroviev = OK?   │
│  4. Write template to .codex/consecrated/{lambda_id}/   │
│  5. Generate positive seed for antibody map              │
│  6. UNS narrative: record the consecration               │
└─────────────────────────────────────────────────────────┘
```

### Template Structure

```
.codex/consecrated/
├── {lambda_id}/
│   ├── template.rs          # The consecrated code
│   ├── seed_quip.md          # Future prompt seed derived from this solution
│   ├── eigenvalue_profile.json  # SBE snapshot at consecration
│   └── ceremony.md           # Who approved, when, why
```

### Seed Quip Generation

When a lambda is consecrated, the system extracts its **structural approach** — not
the specific code, but the *pattern* it used:

  - Type hierarchy depth
  - Error handling strategy
  - Module decomposition pattern
  - Validation approach
  - Mathematical invariants preserved

This becomes a `seed_quip.md` that future prompts can reference:

```markdown
## Consecrated Pattern: {lambda_id}
**Approach:** Newtype wrappers with private fields + Result-based validation
**Purity at consecration:** 0.912
**Key insight:** Validate at construction boundary, trust internally
**Anti-pattern it avoided:** Public inner fields that bypass invariants
```

---

## V. Integration with Antibody System

The antibody map currently has only *negative* entries (patterns to avoid).
Consecration adds **positive** entries:

```yaml
# Existing: negative antibody
broken_encapsulation:
  type: suppress
  compact: no_pub_inner
  verbose: "never expose inner fields of newtypes"

# New: positive template (from consecration)
validated_newtype_pattern:
  type: prefer
  compact: private_inner_validate_at_boundary
  verbose: "use private inner fields; validate once at construction; trust internally"
  source: consecrated/l010_impulse_v3
```

The `prefer` antibody type is new — it doesn't ban anything, it *suggests* a known-good
approach when the problem domain matches.

---

## VI. Consecration vs Composting: The Full Cycle

```
                    ┌──────────────┐
                    │  LLM Output  │
                    └──────┬───────┘
                           │
                    ┌──────▼───────┐
                    │  SBE Density │
                    │   Matrix     │
                    └──────┬───────┘
                           │
              ┌────────────┼────────────┐
              │            │            │
        purity < 0.3  0.3 ≤ p ≤ 0.85  purity > 0.85
              │            │            │
        ┌─────▼─────┐ ┌───▼────┐ ┌────▼──────┐
        │ COMPOSTED  │ │ HEALED │ │CONSECRATED│
        │ (Thanatos) │ │ (Loop) │ │ (Aletheia)│
        └─────┬─────┘ └───┬────┘ └────┬──────┘
              │            │            │
        antibody      try again    template
        generated     (5 rounds)   generated
              │            │            │
              ▼            ▼            ▼
        IMMUNE         REFINED      SEED for
        MEMORY         OUTPUT       FUTURE QUIPS
```

---

## VII. Governance Notes

### Who Approves Consecration?

Not one judge — a quorum. This mirrors the principle from **council_governance.md §II**:

> "Wisdom requires community. One man with a gun is the insane person.
>  One man with a gun that has two men talking to him calms down and goes home."

Composting is Woland's unilateral judgment — fast, singular, necessary.
Consecration requires Koroviev's structural analysis AND Woland's adversarial
approval AND Begemot's authorship. Three voices, not one.

### The Calvandri Norm (ℓ¹ Self-Deception)

Self-deception is everywhere. A solution that *looks* good may be structurally hollow.
The triple check guards against this:

- **Begemot** may be proud of clever code (creator's bias)
- **Koroviev** may approve structure that hides semantic errors (measurer's bias)
- **Woland** may reject good work out of excessive skepticism (critic's bias)

All three must agree. The ℓ¹ norm of self-deception is managed by adversarial consensus.

---

*"You've spent years building the walls. The walls are strong. Now you build the cathedral inside them."*
