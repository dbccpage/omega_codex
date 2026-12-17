# Transport IR slice (`aleph_ir/transport_ir.py`)

AuthorityEffect: None. Staged only; not pushed. Written against main pin
`93bb1b931103e483e50c385f448a72ea869d601d`. No shims: this slice adds one
new module and one test file, rewires nothing, and reuses the existing
`aleph_ir/component_boundary.py` (`Component`, `display`, `parent`,
`stable`) by import — relative import with the loose-script fallback
pattern from `evaluate.py` (PR #1500). It does not touch the PR #1500
files (`generalize.py`, `compression.py`, `evaluate.py`, `inventory.py`).

## What it is

A bounded, exact, fail-closed record layer for transport evidence,
distilling ANA-666 `ComponentBoundary` + `One` (Kernel / Fence /
Transport / TOEV0 / Erasure / Capacity) ideas into Python semantics.
Semantics are reimplemented; no Lean code is copied. The module records
and shape-checks evidence; it runs no Lean, proves no equivalence, and
grants no authority. `TransportRecord.verified` means only "no refusals
in the completeness taxonomy" — replay, axiom audit, and environment
manifest fields are producer claims a checker must still discharge.

Exact integers / `Fraction` only. Floats are refused everywhere,
including inside adapter/context/residual trees and substitution
signatures (`float-refused`). Hashes index, never prove equivalence.

## Ideas mapping

| Lean idea | Python realization |
|---|---|
| ComponentBoundary: flatten forgets quoting/boundaries; `A.B.C` vs `A.«B.C»` collide; parent/arity/last-component each repair (Consolidation `distinctions`) | `DeclIdentity(module, name, exact_key)` over `tuple[Component, ...]`; `identity_key()` = components + quoting + module/name split + `exact_key`; `flatten()`/`display_text()` report only; `repair_datum()` = `(parent display, arity, last component)`; `display_collision` / `find_display_collisions`; `identity_from_display()` always refuses (`display-only-identity-refused`) |
| Hashes index, never prove (estate convention; detector candidates) | `LawFingerprint`: sha256 preimage `law-fp/v1` over canonical JSON of law, relation, direction, restrictions (sorted), subject components + exact key, canonicalized substitution signature (tuples→lists, dict keys sorted). `law_candidate_match` returns only `candidate` / `no-candidate`; there is no verified status in its vocabulary |
| Transport with explicit residuals; loss routes to a taxonomy (One.Transport `residual`, TOEV0 `Loss`/`obstruction`) | `TransportRecord` frozen dataclass: src/dst `DeclIdentity`, relation allowlist (`transport`, `equivalence`, `definitional-equality`, `logical-equivalence`, `refinement`), direction (`forward`/`backward`/`bidirectional`), adapter tree, context telescope `((name, type_tree), ...)`, obligations/discharged, residuals, `environment_kind`, toolchain, `replay_passed`, axioms, exact costs. `refusals()` / `refusal()` / `completeness()` taxonomy; `content_key()` = sha256 `transport-record/v1` over all fields, endpoint identity keys (not displays) |
| Kernel `O pi need a b`: equal report, unequal demand; `Cert` | `ObstructionRecord` / `make_obstruction`: construction refuses `reports-differ` and `demands-equal`; carries `demand_class`, `scope`, optional witness elements and `transport_content_key` link; `route_failed_transport` routes a refused transport + O witness to an obstruction, and refuses a complete transport (`transport-not-failed`) |
| Fence: empty carrier has no witness; Kernel empty source has neither O nor decoder | `make_obstruction(carrier=[])` → `empty-carrier`; `factors_finite([], ...)` → `empty-carrier` (no factors claim from empty); `kernel_pattern([], []) == ()` asserts nothing |
| Kernel `kernelPattern`, `Joint` least repair (`joint_least`), `Factors` decoder-or-obstruction (`free_or_paid` finite form) | `kernel_pattern(carrier, report)` partition tuple-of-tuples, canonical order; `joint_pattern` = kernel of `(report, demand)` = meet of the two partitions (`meet_partitions` exposed and checked equal in tests); `factors_finite` returns `FactorsResult(factors, decoder | obstruction_pair + ObstructionRecord)`, exhaustive over the carrier, bound `MAX_FINITE_CARRIER = 10000` (`carrier-too-large`) |
| Erasure `Boundary.noScalar`: no scalar faithfully encodes multi-coordinate cost; Capacity: cost relative to declared presentation, zero cost needs anti-smuggling | `CostVector(adapter, residual, certificate, generator, substitution)` with no total/scalar method; `cost_vector(transport, generator_cost, substitution_cost)` refuses incomplete transports; only scalar is the declared exact quotient `collection_ratio` → `Fraction`, `ratio_exact` → reduced `[num, den]`, refusing zero/bool/float denominators |
| Capacity anti-smuggling at zero cost | Identity rule (decided here): `src == dst` by identity key is allowed only with `adapter_tree=None`; a non-`None` adapter on identical endpoints refuses (`identity-with-adapter`) — a loop/automorphism needs a distinct endpoint generation (different `exact_key`) or a future relation. Distinct endpoints require an adapter (`missing-adapter`) and may not claim an identity adapter (`identity-adapter-for-distinct-endpoints`) |

## Refusal taxonomy (TransportRecord)

`invalid-src`, `invalid-dst`, `invalid-relation`, `invalid-direction`,
`missing-adapter`, `identity-with-adapter`,
`identity-adapter-for-distinct-endpoints`, `invalid-adapter`,
`invalid-context` (malformed/duplicate telescope names),
`invalid-obligations` / `duplicate-obligations`, `invalid-discharged` /
`duplicate-discharged`, `undischarged-obligations`,
`discharged-not-obligated`, `undeclared-residuals` (`residuals=None`;
`residuals=()` is declared-none and hashes differently),
`invalid-residuals`, `environment-not-full-manifest` (anything other
than exactly `full-environment-manifest`, incl. the partial replay
fingerprint), `missing-toolchain`, `replay-not-passed` (`replay_passed`
must be exactly `True`, not `1`), `invalid-axioms`, `sorry-axiom`
(`sorryAx` or `*.sorryAx`), `invalid-cost:<field>` (bool, negative,
float, or non-int adapter/residual/certificate cost).

Construction of `TransportRecord` is deliberately permissive so
incomplete evidence can be recorded and refused by taxonomy rather than
crashing a producer; `DeclIdentity`, `LawFingerprint`,
`ObstructionRecord`, and `CostVector` refuse malformed values at
construction (`RefusalError` with a stable `.code`).

## Fences — what this does not establish

- No equivalence, definitional equality, or law validity: fingerprint
  equality is `candidate` only; a complete transport record is
  shape-complete evidence, not a checked proof.
- No Lean execution, replay, or axiom audit is performed here;
  `replay_passed` / `axioms` / `environment_kind` / `toolchain` are
  recorded claims. Wiring to `verify.py` (below) is what discharges them.
- Identity is only as good as the producer's components + `exact_key`;
  display strings are never upgraded to identity, and an unrecorded
  `exact_key=None` is a distinct state, not a wildcard match.
- Finite checks are exhaustive only over the supplied carrier
  (≤ 10,000 elements, canonically distinct); they say nothing about
  elements outside it. Decoder keys for unhashable report values are
  canonical JSON strings.
- Costs are exact counts in a declared presentation, not a measured
  complexity bound; the ratio is a declared quotient, not a faithful
  scalar encoding of the cost order (`noScalar`).
- Nothing is persisted: no index schema change, no rows written, no
  `__init__.py` export added (that edit belongs to the landing change,
  together with the wiring below).

## Next wiring steps

1. **Index v5** (`aleph_ir/index.py`, currently `SCHEMA_VERSION = 4`):
   add `transport_record` and `obstruction_record` tables keyed by
   `content_key` (unique), with src/dst declaration FKs resolved through
   seam-aware identity (module/name components + `exact_key`, not the
   display `module`/`name` strings alone — v5 needs component columns or
   a canonical components JSON on `declaration`, plus a display-collision
   audit over existing rows before backfill). Store the full canonical
   payload, `refusals_json`, and `evidence_version`; reuse the
   `_active_decl` stale/superseded rejection and the
   refusal-not-migration story for v4→v5. `law_candidate.detail_json`
   should carry the `law-fp/v1` fingerprint so candidate generation
   dedups on it; `counterexample` rows should link
   `obstruction_record.content_key` instead of free-form witness JSON
   where the witness is an O pair. Checked edges should reference the
   transport record that carries their adapter/residuals/costs, with
   `evidence_complete` requiring `TransportRecord.verified`.
2. **Verify** (`aleph_ir/verify.py`): producer of record fields — emit
   `adapter_tree` from the elaborated proof term, context telescope from
   binders, obligations from hypotheses, residuals from whatever the
   contract could not discharge, `environment_kind` from
   `compute_env_digest` completeness (full manifest only when the digest
   covers the whole environment), `replay_passed` from an actual clean
   recompile, `axioms` from `#print axioms`. A `sorryAx` or partial
   environment must land as a refused record, not be filtered out
   upstream. Map verify's fine classes onto the relation allowlist
   explicitly (e.g. `full-domain-logical-equivalence` →
   `logical-equivalence` + direction) rather than passing strings
   through.
3. **Detect** (`aleph_ir/detect.py`): `LawHit` → `LawFingerprint`
   (law, relation, direction, `domain_restrictions`, subject identity
   from the record's components + `exact_key`, `substitution_signature`
   canonicalized); fingerprint-equal hits across declarations become
   candidate pairs for verify, recorded as `candidate` only.
   `detect`'s exact/definitional-equality candidate pairs should mint
   incomplete `TransportRecord`s (adapter absent until verify supplies
   one) so the refusal taxonomy, not ad-hoc dicts, tracks what is owed.
4. **Landing**: add `transport_ir` to `aleph_ir/__init__.py` exports,
   run the full regression (`tests/run_regression.py`) plus this test
   file in-tree, and only then consider retiring any ad-hoc
   candidate/evidence dict shapes the records replace (single owner, no
   forwarding shims).

## Tests

`tests/test_transport_ir.py` (unittest): display collision
`A.B.C` vs `A.«B.C»`, repair datum, exact-key/split identity,
display-only refusal, fingerprint candidate-not-verified, restriction /
dict-order invariance, seam no-candidate, missing/identity adapter,
partial environment, `sorryAx`, undischarged/extra obligations,
undeclared vs declared-none residuals, bool/negative/float costs,
relation/direction/replay/toolchain refusals, O-witness near misses
(reports differ, demands equal, empty carrier, witness not in carrier),
route-failed-transport, kernel/joint partitions (joint = meet, least),
factors decoder + obstruction pair, carrier bound, exact reduced ratio
and its refusals.

Run (in-tree, once landed beside `component_boundary.py`):

```sh
python3 -m unittest tests.test_transport_ir -v
```
