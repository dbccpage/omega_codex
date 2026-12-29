from __future__ import annotations

"""Domain ports for the Omega Autopoiesis Engine.

Defines interfaces for:
1. HarvestVaultPort: Content-addressed storage (CAS) and snapshot registry.
2. PharmacyCatalogPort: Antibody persistence and catalog updates.
3. SkillsRegisterPort: Proposed skills register persistence.

AuthorityEffect: None.
"""
from dataclasses import dataclass
from typing import Any, Iterator, Mapping, Protocol, Sequence
from .entities import HarvestSnapshot, MinedAntibody, MinedSkillProposal
from .harvest_vault_port import HarvestVaultPort
from .pharmacy_catalog_port import PharmacyCatalogPort
from .skills_register_port import SkillsRegisterPort
from .artifact_location import ArtifactLocation
from .harvest_source_file import HarvestSourceFile
from .harvest_source_port import HarvestSourcePort
