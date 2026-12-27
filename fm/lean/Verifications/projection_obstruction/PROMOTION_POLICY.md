# Promotion policy — PR #1531 (PO→Aleph), authoritative for Repair 2

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed** by
this slice, no merge, no deletions, no status upgrades.

This document is the single authoritative definition of `PROMOTED` for the
1175-row crosswalk (`fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`)
and for every `paper_claim_ledger.canonical_refs.md` snippet. Where any PR
body, census, audit, or snippet disagrees with this document, this document
and the TSV rows it enumerates govern, and the disagreeing text is to be
corrected — not the other way round. In particular:

- **PROMOTED = 26 rows.** Not 0 ("PROMOTED 0 deliberate" in the earlier PR
  body is superseded and must not be reinstated) and not 28 (the inherited
  pre-correction count; see "Excluded near-misses" below).
- 26 counts **crosswalk rows**, not declarations and not new theorems.
  The 26 rows name 42 canonical declarations in total (the three W4 rows
  bundle 8+5+6 declarations). Row count, declaration count, and
  PR-introduced theorem count are three different numbers; do not conflate
  them in any headline.

## Definition

A crosswalk row is `PROMOTED` if and only if **all** of the following hold:

1. `disposition = PROMOTED` and `verified_status = PROVED` (kernel-checked
   Lean statement, exactly as scoped; a specialization proves only that
   specialization).
2. The destination is a **canonical Aleph module** (under `fm/lean/Aleph/`,
   not a `Discovery/` module, not a paper-local file), and that module file
   is present in the staged tree — fetched, not merely named.
3. `canonical_declaration` names at least one declaration, and every named
   declaration is present in that module file.
4. The destination is not marked unfetched / 429 / predecessor in the
   canonical module or declaration fields. No verified-owner disposition
   (`PROMOTED` / `EXISTING_OWNER` / `DISCHARGED`) may rest on an unfetched
   body.
5. The row identity is unique: `(source_path, claim_id)` occurs exactly
   once in the TSV, and the promoted identity `(source_paper, claim_id)`
   occurs exactly once in the authoritative list below.

Anything failing one clause is not promoted, whatever its row shape. A
correspondence claim is never promoted by the shape of its row, and a
compound claim never inherits the strongest component's status.

## What PROMOTED is not

- `DISCHARGED` in Discovery (301 of 308 DISCHARGED rows name no canonical
  declaration) is proved-in-place, **not** promotion; single-owner transfer
  plus same-commit local deletion is still pending and deletion is
  Jeremy's call.
- `EXISTING_OWNER` means the content already lived with a canonical owner;
  it is not a promotion performed by this PR. The 16 gauge-owner appended
  theorems carry no PROMOTED rows.
- A module-registration row naming no declaration is not a promotion; the
  module's content rows carry their own dispositions.
- A row whose destination is a Discovery module is not promoted, even if
  proved there.

## Excluded near-misses (why 28 became 26)

- `OWNER-13.11.CoveringHigherSynthesis` — module-registration row, no
  declaration: `INVALID`/`BLOCKED`. Its content is the 19 W3 rows.
- `QM-082-C1` — destination is Discovery `AbsorbResidue`, not a canonical
  owner, and the result is a 2×2 scaled specialization: `CONDITIONAL`.

## Authoritative census

26 = 1 atlas row (110 claim `C09`, the only PROMOTED atlas row) + 3 W1 rows
(`FiberDescentClassifier`, 4 classifier rows with C09) + 19 W3 rows
(`0.4.1.13.11.CoveringHigherSynthesis`) + 3 W4 rows
(`0.4.2.11.0.ObserverDynamicsSeparation`). Per-snippet PROMOTED row counts
(atlas table + owner/new-theorem table combined) are 020: 0 · 030: 0 ·
040: 0 · 050: 3 · 060: 19 · 070: 0 · 080: 0 · 110: 4, summing to 26; each
snippet header states its own count and the checker enforces it.

The machine-readable block below is parsed by
`check_crosswalk_reconciliation.py` in this directory. The checker fails
closed if this file or block is missing or unparseable, if the block
contains a duplicate identity, if `PROMOTED_COUNT` disagrees with the
number of listed identities, or if the set of TSV `PROMOTED` identities
differs from the listed set in either direction (missing or extra).
Changing the promoted set therefore requires changing this document and
the TSV together, in the same commit, with the reason stated here.

```text
PROMOTED_COUNT=26
PROMOTED_IDENTITIES_BEGIN
110_fiber_descent_and_observational_obstruction|C09
110_fiber_descent_and_observational_obstruction|W1-01
110_fiber_descent_and_observational_obstruction|W1-02
110_fiber_descent_and_observational_obstruction|W1-03
060/070|W3-pairwise_agree_glues
060/070|W3-finite_support_defect_criterion
060/070|W3-pairwise_satisfiable_not_joint
060/070|W3-cycle_family_local_green_global_red
060/070|W3-bell_local_green_global_red
060/070|W3-payload_green_curvature_red
060/070|W3-flatness_is_the_triple_condition
060/070|W3-cech_cocycle_without_generic_h2
060/070|W3-holonomy_exactness
060/070|W3-hollow_vs_filled_triangle
060/070|W3-coefficient_dependence_of_exactness
060/070|W3-context_graph_boundary_exactness
060/070|W3-cap_search_none_is_family_exact
060/070|W3-complementary_projection_dynamics
060/070|W3-noncommuting_idempotents
060/070|W3-retraction_defect_separation
060/070|W3-product_projector_dynamics
060/070|W3-zero_residual_is_not_demand_fidelity
060/070|W3-graded_square_fence
050/080|W4-SEP-STRUCT
050/080|W4-SEP-DYN
050/080|W4-SEP-CERT
PROMOTED_IDENTITIES_END
```

## Pins

Audited PR #1531 head `a209d5c4` (full:
`a209d5c436559c75e4031da2d6f34b3335ea7214`); base main
`3deaf5d7118b78a2363fbbbf427c6af3741238d1`. Snippet headers cite the
audited head, not whatever head a later push creates; when the repair
lands, the parent updates the PR description, and header pins are
re-audited rather than silently rewritten. The stale `81b193e2` pin must
not appear in any snippet header.

## What this policy does not establish

No aggregate `lake build Aleph` on the exact PR tree (BLOCKED: 435/485
imports present locally, 50 absent), no semantic equivalence between a
crosswalk row and its canonical declaration beyond the named-declaration
presence check, and no authority or genesis effect. Merge, deletion, and
retirement remain Jeremy's.
