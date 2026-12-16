# Observer-relative nonidentifiability

AuthorityEffect: None.

PR #1458; source staging base `d54ac5a1afea9b48b35f5f01d1b70d388d4c21af`.
Module: `fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean`.
Namespace: `Aleph.Discovery.ObserverRelativeNonidentifiability`.

## Current scope

- 45 theorem declarations and 45 corresponding `#print axioms` commands.
- One import: `Aleph.«0.0.0.0.3.Obstruction»`; the no-decoder results specialize the canonical `O_blocks_factors` theorem.
- `fm/lean/Aleph.lean` adds one import for this module.
- Exact identifiability is a singleton residual; witness-relative identifiability additionally requires nonempty evidence and witness agreement.
- A completing extension restricts the original admissible class. For natural-number costs, a minimum exists conditional on at least one completing extension; uniqueness is not guaranteed.
- The displayed fixed-pair one-bit receipt reads the answer; no independent measurement procedure is constructed.

## Verification and reproduction

The prior repair reported successful Lean 4.33.0 and 4.35.0 checks in the fetched Obstruction dependency closure, with identical axiom output. The checked-in [AXIOM_AUDIT.txt](AXIOM_AUDIT.txt) records 31 axiom-free theorems, 12 depending only on `propext`, and 2 depending on `propext`, `Classical.choice` and `Quot.sound`; none report `sorryAx`. These are recorded results, not a fresh aggregate build.

From the repository root:

```sh
python3 fm/lean/docs/observer-relative-nonidentifiability/check_observer_nonident.py
cd fm/lean
lake build Aleph
```

The Python checker enumerates the 16 finite models, all 65,536 admissible subsets, finite decoders and receipt controls. Its general-type counterparts require Lean verification. The previous repair reported 327,805 checks; the current checker strengthens the criterion comparisons without increasing the number of check calls. The exact-tree aggregate build remains unverified here.

## Boundaries

- Other owner relationships remain statement-level; no joint build with those owners is claimed.
- The particular coupling law supplied in the module is sufficient, not necessary, for identifiability.
- Existence of a permitted completing extension, a uniqueness condition when required, and an equivalence relation for the quotient reading are additional terms, not consequences of the finite example.
- No empirical application, independent sensor, irreducibility, metric interpretation, or product defect is established.

See [CROSSWALK.md](CROSSWALK.md) for the claim mapping. The root README is unchanged from the PR base; the obsolete root crosswalk is removed.
