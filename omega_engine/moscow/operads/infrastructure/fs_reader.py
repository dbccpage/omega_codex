from __future__ import annotations

"""Strict read-only filesystem and in-memory readers for the legacy WAS estate."""
import hashlib
import json
import re
from collections.abc import Mapping
from pathlib import Path, PurePosixPath
from typing import Any
import yaml
from omega_engine.moscow.operads.domain.capability_catalog_v1 import (
    CapabilityCatalogV1,
    decode_capability_catalog,
)
from .legacy.models import (
    ADMITTED_RESIDUAL,
    DECLARATION_COMPATIBILITY_DEFAULTED,
    DECLARATION_STRICT_EXPLICIT,
    AgentSpecV1,
    LegacyEstateSnapshotV1,
    SkillOperationV1,
    SkillSpecV1,
    WorkflowEdgeV1,
    WorkflowNodeV1,
    WorkflowSpecV1,
    normalize_estate_path,
)
from .fs_reader_support import FRONTMATTER_REGEX
from .fs_reader_support import _EXPLICIT_OPERATION_FIELDS
from .fs_reader_support import _canonical_source_digest
from .missing_frontmatter_error import MissingFrontmatterError
from .fs_reader_support import parse_skill_frontmatter
from .fs_reader_support import parse_skill_operation
from .read_only_estate_fs_reader import ReadOnlyEstateFSReader
