# Woland

Woland-only Lean lives in this directory. The paper is
[`ANA-003-WOLAND`](../../../../../atlas/ANA-003-WOLAND/paper.md) (integrated from `ANA-998-WOLAND-RETINUE`).

`RetinueRun.lean` records the decisions the finished `W-RUN` wave checks:
exact archive admission, recorded model ids compared by string equality, a refused live mode,
the missing `FUGU_BASE_URL` error string, the two held-out extraction paths,
and an empty `W-RUN` archive list. It does not open a later wave.

The other modules are deliberately small, core-Lean repair kernels.
`W-RUN` does not execute them:

- `AdditiveRepair.lean` proves exact integer aggregate replacement and delta
  telescoping.  It does not certify rounded floating-point arithmetic.
- `ProjectionCertificate.lean` records consequences of explicitly supplied
  projection laws.  It makes no existence, basis, norm, or canonicality claim.
- `DirectedSystem.lean` records finite directed carriers, compatible report and
  demand maps, and coherent obstruction sections.
- `GradedFactorization.lean` records a depth-indexed report and a concrete
  obstruction certificate; it intentionally does not pretend to define an
  iterated `Joint` without fixing its changing codomain.

- The operad kernel is at `fm/lean/OmegaEngine/Moscow/Operads`. The module
  path is `OmegaEngine.Moscow.Operads`.

These modules moved here from `fm/lean/Aleph/Woland`; their module path is
`OmegaEngine.Moscow.Woland`. The modules have no Mathlib dependency.
Analytic, physical, and runtime claims remain outside this directory until
their assumptions are stated and proved explicitly.
