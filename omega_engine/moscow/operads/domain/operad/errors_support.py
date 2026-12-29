from __future__ import annotations

from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Callable, Generic, TypeVar, Union

T = TypeVar("T")
E = TypeVar("E", bound="DomainError")
U = TypeVar("U")
SKILL_SIGNATURE_REFUSAL_CODES: tuple[str, ...] = (
    "UNREADABLE_SKILL_FILE",
    "MISSING_FRONTMATTER",
    "FRONTMATTER_YAML_ERROR",
    "FRONTMATTER_NOT_A_MAPPING",
    "SOURCE_COLOURS_NOT_A_LIST",
    "INVALID_ARITY",
    "UNADMITTED_TARGET_COLOUR",
    "UNADMITTED_SOURCE_COLOUR",
    "DUPLICATE_OPERATION_ID",
    "OPERATION_NOT_ADMITTED",
)
