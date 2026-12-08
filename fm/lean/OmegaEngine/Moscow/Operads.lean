import Init
import OmegaEngine.Moscow.Operads.Colours
import OmegaEngine.Moscow.Operads.Planar
import OmegaEngine.Moscow.Operads.Subcolours
import OmegaEngine.Moscow.Operads.Polarized
import OmegaEngine.Moscow.Operads.WolandSwarm
import OmegaEngine.Moscow.Operads.AxiomAudit

/-!
# OmegaEngine.Moscow.Operads — Canonical Lean 4 Operads Barrel

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Canonical consolidation of `OP-01`..`OP-19` and Woland swarm operad formalizations
under Lean `4.33.0` (`import Init` only, zero `sorry`, zero custom axioms, zero
`Classical.choice`), strictly on declared `Terms` (`holds_on`, `supplies_terms`,
`Receipt`, `AuthorityEffect.none`, `AuthorizedBy.none`).

Submodules:
- `OmegaEngine.Moscow.Operads.Colours`     : `C_10`, `SwarmWing`, `DdcOp`, `EstateHostSeat`, `Terms`, `Receipt`
- `OmegaEngine.Moscow.Operads.Planar`      : `OP-01`..`OP-17` planar tree operad, slice closure, exact Treg/residuals
- `OmegaEngine.Moscow.Operads.Subcolours`  : `OP-18` 8 subcolours, erasure functor, constructive associativity, 5 lifecycle facets
- `OmegaEngine.Moscow.Operads.Polarized`   : `OP-09` + `OP-19` 4-polarity core, FindingMonotonicity, Law 4/8
- `OmegaEngine.Moscow.Operads.WolandSwarm` : `SwarmSpecialization`, `SkillOperand`, `TwoSignalScreen`, `WorkflowQuotient`, `GateIdeal`, `ExplicitInputAction`, `DemandStep`/`HostStep`
- `OmegaEngine.Moscow.Operads.AxiomAudit`  : `#print axioms` census across all submodules.
-/
