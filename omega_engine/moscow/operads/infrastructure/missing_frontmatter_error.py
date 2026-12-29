from __future__ import annotations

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
from .fs_reader_support import (
    FRONTMATTER_REGEX,
    _EXPLICIT_OPERATION_FIELDS,
    _canonical_source_digest,
    parse_skill_frontmatter,
    parse_skill_operation,
)


class MissingFrontmatterError(ValueError):
    """A skill document carries no frontmatter block at all."""
