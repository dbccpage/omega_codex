"""Pure JSON and equality helpers for workbench value objects.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, is_dataclass
from enum import Enum
from fractions import Fraction
from pathlib import Path, PureWindowsPath
from types import MappingProxyType
from typing import Any, Mapping


def fraction_text(value: Fraction) -> str:
    """Render an exact rational in a compact, JSON-safe form."""

    if value.denominator == 1:
        return str(value.numerator)
    return "{0}/{1}".format(value.numerator, value.denominator)


def _mapping_key(value: Any) -> str:
    if isinstance(value, tuple):
        return "(" + ", ".join(_mapping_key(item) for item in value) + ")"
    if isinstance(value, Fraction):
        return fraction_text(value)
    return str(value)


def to_jsonable(value: Any) -> Any:
    """Convert common exact/demo data into deterministic JSON-compatible data."""

    if isinstance(value, Fraction):
        return fraction_text(value)
    if isinstance(value, Path):
        return value.as_posix()
    if isinstance(value, Enum):
        return to_jsonable(value.value)
    if is_dataclass(value) and not isinstance(value, type):
        return to_jsonable(asdict(value))
    if isinstance(value, Mapping):
        return {
            _mapping_key(key): to_jsonable(item)
            for key, item in sorted(value.items(), key=lambda pair: _mapping_key(pair[0]))
        }
    if isinstance(value, (list, tuple)):
        return [to_jsonable(item) for item in value]
    if isinstance(value, set):
        return [to_jsonable(item) for item in sorted(value, key=str)]
    return value


def freeze_value(value: Any) -> Any:
    """Copy a nested mapping into an immutable structure."""

    if isinstance(value, Mapping):
        frozen = {freeze_value(key): freeze_value(item) for key, item in value.items()}
        return MappingProxyType(frozen)
    if isinstance(value, (list, tuple)):
        return tuple(freeze_value(item) for item in value)
    if isinstance(value, set):
        return tuple(freeze_value(item) for item in sorted(value, key=str))
    return value


def hash_value(value: Any) -> Any:
    """Hash key for frozen mappings, independent of insertion order."""

    if isinstance(value, Mapping):
        pairs = tuple(
            sorted(
                ((hash_value(key), hash_value(item)) for key, item in value.items()),
                key=repr,
            )
        )
        return pairs
    if isinstance(value, tuple):
        return tuple(hash_value(item) for item in value)
    if isinstance(value, list):
        return tuple(hash_value(item) for item in value)
    return value


def require_text(value: object, field_name: str) -> str:
    if type(value) is not str or not value.strip():
        raise ValueError("{0} must be a non-empty string".format(field_name))
    return value


def require_relative_path(value: object, field_name: str) -> Path:
    # A repository-relative path cannot depend on a drive or root on either host.
    # Path.is_absolute() alone accepts Windows paths on POSIX and drive-relative
    # or root-relative paths on Windows.
    if (
        not isinstance(value, Path)
        or value.anchor
        or PureWindowsPath(value).anchor
        or len(value.parts) == 0
    ):
        raise ValueError("{0} must be a non-empty relative Path".format(field_name))
    return value


def require_flag(value: object, field_name: str) -> bool:
    if type(value) is not bool:
        raise ValueError("{0} must be a bool".format(field_name))
    return value


def require_count(value: object, field_name: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("{0} must be a non-negative int".format(field_name))
    return value
