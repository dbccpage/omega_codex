import Init
import OmegaEngine.Moscow.Woland.AdditiveRepair
import OmegaEngine.Moscow.Woland.DirectedSystem
import OmegaEngine.Moscow.Woland.GradedFactorization
import OmegaEngine.Moscow.Woland.ProjectionCertificate
import OmegaEngine.Moscow.Woland.RetinueRun

/-!
# OmegaEngine.Moscow.Woland — Canonical Lean 4 Woland Barrel

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

The Woland-only Lean modules formerly at `fm/lean/Aleph/Woland`, consolidated
under `OmegaEngine.Moscow.Woland` (Lean `4.35.0`, core only, zero Mathlib,
zero `sorry`). Declarations are unchanged from the Aleph.Woland originals;
only namespaces and module paths moved.

Submodules:
- `OmegaEngine.Moscow.Woland.AdditiveRepair`        : exact integer aggregate replacement, delta telescoping
- `OmegaEngine.Moscow.Woland.DirectedSystem`        : finite directed carriers, compatible report/demand maps, coherent obstruction sections
- `OmegaEngine.Moscow.Woland.GradedFactorization`   : depth-indexed report, concrete obstruction certificate
- `OmegaEngine.Moscow.Woland.ProjectionCertificate` : consequences of explicitly supplied projection laws
- `OmegaEngine.Moscow.Woland.RetinueRun`            : W-RUN wave decisions recorded on strings

The operad kernel lives separately at `OmegaEngine.Moscow.Operads`.
-/
