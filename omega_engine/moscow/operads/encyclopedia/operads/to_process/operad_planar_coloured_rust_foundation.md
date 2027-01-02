# Rust planar coloured foundation

- **Kind:** operad implementation
- **Type:** planar, coloured, ordered, partial substitution
- **Source:** [omega_engine/crates_rs/omega_operad_theory/src/foundation/colored_operad.rs](../../../../crates_rs/omega_operad_theory/src/foundation/colored_operad.rs)
- **Source symbol:** `PlanarColoredOperad`
- **Source revision:** `98bdcff2dfb60feee1f19d8123b7212e8b6c5ee9` (working tree inspected; see repository for subsequent changes)
- **AuthorityEffect:** None
- **Evidence:** source inspection; no build or proof replay in this catalog pass

## Structure and relations

Named colour and operation sets; optional closed universe; identities can be inserted. `partial_compose` checks slot bounds and colour equality, then returns a new signature with ordered inputs spliced.

## Boundary and open work

The returned operation is not automatically added to the generator registry. The existence of methods or tests does not prove closure or the operad laws.

For shared variables, terms, residual policy and evidence vocabulary, see the [master dictionary](../../../../../atlas/ANA-005-OPERADS/docs/operads_master_dictionary.md).
