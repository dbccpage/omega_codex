from __future__ import annotations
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
from .capability_catalog_compiler_support import (
    CATALOG_FILENAME,
    COLOUR_DESCRIPTIONS,
    HOST_NAMES,
    INVENTORY_PATH,
    ROLES_PATH,
    SCRIPT_EXECUTORS_PATH,
    SIGNATURE_FILENAME,
    SLICES_FILENAME,
    _agent_from_source,
    _agents_from_roles,
    _atomic_write,
    _bind_executors,
    _canonical_source_digest,
    _construct_mapping,
    _frontmatter,
    _generated_skill,
    _main,
    _neutral_path,
    _read_tracked,
    _refuse,
    _required_text,
    _skill_from_source,
    _string_list,
    compile_capability_catalog,
    executor_bindings,
    git_tracked_estate_inventory,
    projection_bytes,
    render_agent_slices,
    render_operad_signature,
    script_bindings,
    verify_host_projections,
    write_host_projections,
)


@dataclass(frozen=True, slots=True)
class TrackedEstateInventoryV1:
    paths: tuple[str, ...]

    def __post_init__(self) -> None:
        if not self.paths or self.paths != tuple(sorted(set(self.paths))):
            _refuse(
                "TRACKED_INVENTORY_REFUSED",
                "inventory",
                "paths must be non-empty, sorted, and unique",
            )
        for path in self.paths:
            if (
                type(path) is not str
                or "\\" in path
                or path.startswith("/")
                or any((part in {"", ".", ".."} for part in path.split("/")))
            ):
                _refuse("TRACKED_PATH_REFUSED", "inventory", repr(path))
