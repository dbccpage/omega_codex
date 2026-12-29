from __future__ import annotations

from dataclasses import dataclass

REQUIRED_FRONTMATTER: tuple[str, ...] = (
    "pattern_id",
    "name",
    "category",
    "operad_type",
    "operad_source_colours",
    "operad_target_colour",
    "operad_arity",
    "operad_residual",
    "dual_pattern",
    "language",
    "authority_effect",
)
