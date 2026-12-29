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


class CatalogCompileRefusal(ValueError):
    def __init__(self, code: str, locus: str, detail: str) -> None:
        super().__init__(f"{code}:{locus}:{detail}")
        self.code = code
        self.locus = locus
        self.detail = detail
