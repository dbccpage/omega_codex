from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[4]))
    __package__ = "omega_engine.moscow.operads.infrastructure"
"Compile the Git-tracked agent/skill estate into deterministic projections.\n\nOnly direct, Git-tracked canonical entrypoints are eligible. On-disk cache\ndirectories and untracked packages never enter the catalog by discovery.\nGenerated projections carry declarations and digests with AuthorityEffect\n``none``; executor reachability, health, and authorization are later facets.\n"
import argparse
import hashlib
import json
import os
import subprocess
import sys
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, NoReturn
import yaml
from omega_engine.moscow.operads.domain.capability_catalog_v1 import (
    BOUND_EXECUTOR_V1,
    OPERAD_COLOURS_V1,
    AgentCapabilityV1,
    CapabilityCatalogRefusal,
    CapabilityCatalogV1,
    ExecutorBindingV1,
    ResourceRefV1,
    SkillCapabilityV1,
    compute_agent_license_digest,
    decode_capability_catalog,
    encode_capability_catalog,
    seal_capability_catalog,
)
from .capability_catalog_compiler_support import HOST_NAMES
from .capability_catalog_compiler_support import CATALOG_FILENAME
from .capability_catalog_compiler_support import SIGNATURE_FILENAME
from .capability_catalog_compiler_support import SLICES_FILENAME
from .capability_catalog_compiler_support import INVENTORY_PATH
from .capability_catalog_compiler_support import SCRIPT_EXECUTORS_PATH
from .capability_catalog_compiler_support import ROLES_PATH
from .capability_catalog_compiler_support import COLOUR_DESCRIPTIONS

if frozenset(COLOUR_DESCRIPTIONS) != OPERAD_COLOURS_V1:
    raise RuntimeError("colour descriptions do not cover the admitted vocabulary exactly")
from .catalog_compile_refusal import CatalogCompileRefusal
from .capability_catalog_compiler_support import _refuse
from ._duplicate_refusing_loader import _DuplicateRefusingLoader
from .capability_catalog_compiler_support import _construct_mapping

_DuplicateRefusingLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _construct_mapping
)
from .tracked_estate_inventory_v1 import TrackedEstateInventoryV1
from .capability_catalog_compiler_support import git_tracked_estate_inventory
from .capability_catalog_compiler_support import _frontmatter
from .capability_catalog_compiler_support import _required_text
from .capability_catalog_compiler_support import _string_list
from .capability_catalog_compiler_support import _canonical_source_digest
from .capability_catalog_compiler_support import _read_tracked
from .capability_catalog_compiler_support import _neutral_path
from .capability_catalog_compiler_support import _generated_skill
from .capability_catalog_compiler_support import _skill_from_source
from .capability_catalog_compiler_support import _agent_from_source
from .capability_catalog_compiler_support import executor_bindings
from .capability_catalog_compiler_support import script_bindings
from .capability_catalog_compiler_support import _bind_executors
from .capability_catalog_compiler_support import _agents_from_roles
from .capability_catalog_compiler_support import compile_capability_catalog
from .capability_catalog_compiler_support import render_operad_signature
from .capability_catalog_compiler_support import render_agent_slices
from .capability_catalog_compiler_support import projection_bytes
from .capability_catalog_compiler_support import _atomic_write
from .capability_catalog_compiler_support import write_host_projections
from .capability_catalog_compiler_support import verify_host_projections
from .capability_catalog_compiler_support import _main

if __name__ == "__main__":
    raise SystemExit(_main())
from .capability_catalog_compiler_support import _EXPORTS as __all__
