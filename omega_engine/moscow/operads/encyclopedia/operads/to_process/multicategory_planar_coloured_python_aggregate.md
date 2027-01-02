# Python coloured aggregate

- **Kind:** symbolic implementation
- **Type:** planar, coloured, non-symmetric
- **Source:** [omega_engine/moscow/operads/domain/operad/coloured_operad.py](../../domain/operad/coloured_operad.py)
- **Source symbol:** `ColouredOperad`
- **Source revision:** `98bdcff2dfb60feee1f19d8123b7212e8b6c5ee9` (working tree inspected; see repository for subsequent changes)
- **AuthorityEffect:** None
- **Evidence:** source inspection; no build or proof replay in this catalog pass

## Structure and relations

Maintains a colour set and operation signatures; partial composition checks index and colour and produces a spliced signature.

## Boundary and open work

The computed signature is returned rather than automatically registered. Unit creation and law verification are distinct; this API is not the historical JSON registry.

For shared variables, terms, residual policy and evidence vocabulary, see the [master dictionary](../../../../../atlas/ANA-005-OPERADS/docs/operads_master_dictionary.md).
