# Rust monoidal planar construction

- **Kind:** operad-related implementation
- **Type:** monoidal, planar, coloured
- **Source:** [omega_engine/crates_rs/omega_operad_theory/src/foundation/monoidal_operad.rs](../../../../crates_rs/omega_operad_theory/src/foundation/monoidal_operad.rs)
- **Source symbol:** `MonoidalOperad`
- **Source revision:** `98bdcff2dfb60feee1f19d8123b7212e8b6c5ee9` (working tree inspected; see repository for subsequent changes)
- **AuthorityEffect:** None
- **Evidence:** source inspection; no build or proof replay in this catalog pass

## Structure and relations

Wraps a planar base; forms tensor colour labels and concatenates inputs for a parallel tensor operation. A separate witness checks tensor arity and input segments.

## Boundary and open work

The construction of labels and an arity witness alone do not prove the monoidal coherence laws or execute operations in parallel.

For shared variables, terms, residual policy and evidence vocabulary, see the [master dictionary](../../../../../atlas/ANA-005-OPERADS/docs/operads_master_dictionary.md).
