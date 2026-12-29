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

FRONTMATTER_REGEX = re.compile("^---[ \\t\\r]*\\n(.*?)\\n---[ \\t\\r]*(?:\\n|\\Z)", re.DOTALL)
_EXPLICIT_OPERATION_FIELDS = (
    "operad_source_colours",
    "operad_target_colour",
    "operad_arity",
    "operad_residual",
)


def _canonical_source_digest(text: str) -> str:
    """Hash UTF-8 text after platform-independent LF normalization."""
    canonical = text.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")
    return f"sha256:{hashlib.sha256(canonical).hexdigest()}"


def parse_skill_frontmatter(text: str) -> dict[str, Any]:
    """Parse YAML frontmatter from a skill document.

    A document with no frontmatter is refused rather than treated as empty.
    Returning ``{}`` meant every declared field fell to a default, so a skill
    that declared no signature was silently handed a fabricated one -- the same
    silent-defaulting failure that let operad colours drift. The Rust reader
    (`omega_oewas::estate`) already refused it; Python now agrees.

    None of the 133 tracked shipped skills is affected: all carry frontmatter.
    """
    from .missing_frontmatter_error import MissingFrontmatterError

    match = FRONTMATTER_REGEX.match(text)
    if not match:
        raise MissingFrontmatterError(
            "skill document has no frontmatter block; a skill that declares no signature must not be given a defaulted one"
        )
    try:
        data = yaml.safe_load(match.group(1))
    except yaml.YAMLError as exc:
        raise ValueError(f"malformed skill frontmatter: {exc}") from exc
    return data if isinstance(data, dict) else {}


def parse_skill_operation(
    content: str, *, operation_id: str, require_explicit: bool
) -> SkillOperationV1:
    """Parse one SkillOperationV1. Strict mode refuses defaults and non-unknown residuals."""
    meta = parse_skill_frontmatter(content)
    if require_explicit:
        missing = [field for field in _EXPLICIT_OPERATION_FIELDS if field not in meta]
        if missing:
            raise ValueError(f"missing explicit operation field: {missing[0]}")
        if "authority_effect" in meta and meta["authority_effect"] != "None":
            raise ValueError("authority_effect must be None when declared")
        residual = meta["operad_residual"]
        if residual != ADMITTED_RESIDUAL:
            raise ValueError(f"operad_residual must be {ADMITTED_RESIDUAL!r}, got {residual!r}")
        raw_source_colours = meta["operad_source_colours"]
        target_colour = meta["operad_target_colour"]
        arity = meta["operad_arity"]
        declaration_status = DECLARATION_STRICT_EXPLICIT
    else:
        raw_source_colours = meta.get("operad_source_colours", ("State",))
        target_colour = meta.get("operad_target_colour", "State")
        residual = meta.get("operad_residual", ADMITTED_RESIDUAL)
        arity = meta.get("operad_arity")
        if arity is None:
            if not isinstance(raw_source_colours, (list, tuple)):
                raise TypeError("operad_source_colours must be a list or tuple")
            arity = len(tuple(raw_source_colours))
        declaration_status = (
            DECLARATION_STRICT_EXPLICIT
            if all((field in meta for field in _EXPLICIT_OPERATION_FIELDS))
            and residual == ADMITTED_RESIDUAL
            and ("authority_effect" not in meta or meta["authority_effect"] == "None")
            else DECLARATION_COMPATIBILITY_DEFAULTED
        )
    if not isinstance(raw_source_colours, (list, tuple)):
        raise TypeError("operad_source_colours must be a list or tuple")
    if type(arity) is not int:
        raise TypeError("operad_arity must be an exact int")
    return SkillOperationV1(
        operation_id=operation_id,
        source_colours=tuple(raw_source_colours),
        target_colour=target_colour,
        arity=arity,
        residual_effect=residual,
        declaration_status=declaration_status,
        authority_effect="None",
    )
