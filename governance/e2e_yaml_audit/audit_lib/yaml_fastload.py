"""Fast JSON-first + yaml.CSafeLoader fallback and ThreadPoolExecutor batch I/O."""

from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, NoReturn

import yaml

UTF8_BOM = b"\xef\xbb\xbf"
_YAML_LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


class _StrictSafeLoader(_YAML_LOADER):  # type: ignore[misc, valid-type]
    """Strict YAML loader rejecting duplicate mapping keys, non-scalar keys, and non-finite floats."""


def _strict_construct_mapping(
    loader: yaml.Loader,
    node: yaml.MappingNode,
    deep: bool = False,
) -> dict[Any, Any]:
    seen: set[Any] = set()
    mapping: dict[Any, Any] = {}
    for key_node, value_node in node.value:
        if isinstance(key_node, (yaml.SequenceNode, yaml.MappingNode)):
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                "non-scalar mapping key not permitted",
                key_node.start_mark,
            )
        key = loader.construct_object(key_node, deep=deep)
        try:
            hash(key)
        except TypeError as exc:
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                f"unhashable mapping key: {exc}",
                key_node.start_mark,
            ) from exc
        if key in seen:
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                f"duplicate mapping key {key!r}",
                key_node.start_mark,
            )
        seen.add(key)
        mapping[key] = loader.construct_object(value_node, deep=deep)
    return mapping


def _strict_construct_float(loader: yaml.Loader, node: yaml.ScalarNode) -> float:
    val = loader.construct_yaml_float(node)  # type: ignore[attr-defined]
    if not math.isfinite(val):
        raise yaml.constructor.ConstructorError(
            "while constructing a float",
            node.start_mark,
            f"non-finite YAML float not permitted: {node.value!r}",
            node.start_mark,
        )
    return float(val)


_StrictSafeLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,
    _strict_construct_mapping,
)
_StrictSafeLoader.add_constructor("tag:yaml.org,2002:float", _strict_construct_float)


def _reject_duplicate_json_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON key not permitted: {k!r}")
        out[k] = v
    return out


class StructuredParseError(ValueError):
    """Raised when a YAML/JSON artifact cannot be parsed or violates UTF-8 encoding rules."""


def reject_non_finite_json(token: str) -> NoReturn:
    """Reject non-standard JSON constants (`NaN`, `Infinity`, `-Infinity`) matching `serde_json`."""
    raise ValueError(f"non-finite JSON constant not permitted: {token!r}")


def _reject_non_finite_json_float(token: str) -> float:
    """Reject overflowing JSON numeric floats (`1e999`, `-1e999`) matching `serde_json`."""
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"non-finite JSON float overflow not permitted: {token!r}")
    return val


def _read_single_yaml(text: str, loader_cls: type) -> Any:
    """Read one YAML document with the given SafeLoader subclass."""
    loader = loader_cls(text)
    try:
        return loader.get_single_data()
    finally:
        loader.dispose()


def sha256_bytes(data: bytes) -> str:
    """Return lowercase hex SHA-256 of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 of file contents."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_structured_bytes(
    raw: bytes,
    *,
    source_name: str = "<memory>",
    reject_bom: bool = True,
    strict: bool = True,
) -> Any:
    """Parse raw UTF-8 bytes using JSON fast-path with strict CSafeLoader YAML fallback."""
    if reject_bom and raw.startswith(UTF8_BOM):
        raise StructuredParseError(f"{source_name}: unexpected UTF-8 BOM")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise StructuredParseError(f"{source_name}: invalid UTF-8: {exc}") from exc

    stripped = text.lstrip()
    if stripped.startswith(("{", "[")):
        try:
            pairs_hook = _reject_duplicate_json_pairs if strict else None
            return json.loads(
                stripped,
                parse_constant=reject_non_finite_json,
                parse_float=_reject_non_finite_json_float,
                object_pairs_hook=pairs_hook,
            )
        except (json.JSONDecodeError, ValueError) as exc:
            raise StructuredParseError(f"{source_name}: malformed JSON: {exc}") from exc

    loader_cls = _StrictSafeLoader if strict else _YAML_LOADER
    try:
        return _read_single_yaml(text, loader_cls)
    except yaml.YAMLError as exc:
        raise StructuredParseError(f"{source_name}: malformed YAML: {exc}") from exc


def load_strict_json_object_bytes(
    raw: bytes,
    *,
    source_name: str = "<memory>",
    reject_bom: bool = True,
) -> dict[str, Any]:
    """Parse raw UTF-8 bytes strictly as a top-level JSON object (no YAML fallback, no NaN/Infinity)."""
    if reject_bom and raw.startswith(UTF8_BOM):
        raise StructuredParseError(f"{source_name}: unexpected UTF-8 BOM")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise StructuredParseError(f"{source_name}: invalid UTF-8: {exc}") from exc

    stripped = text.lstrip()
    if not stripped.startswith("{"):
        raise StructuredParseError(
            f"{source_name}: companion must be outer JSON object starting with '{{', got {stripped[:20]!r}"
        )
    try:
        parsed = json.loads(
            stripped,
            parse_constant=reject_non_finite_json,
            parse_float=_reject_non_finite_json_float,
            object_pairs_hook=_reject_duplicate_json_pairs,
        )
    except (json.JSONDecodeError, ValueError) as exc:
        raise StructuredParseError(f"{source_name}: malformed JSON: {exc}") from exc
    if not isinstance(parsed, dict):
        raise StructuredParseError(
            f"{source_name}: expected top-level JSON object, got {type(parsed).__name__}"
        )
    return parsed


def load_strict_json_object_file(path: Path, *, reject_bom: bool = True) -> dict[str, Any]:
    """Read and strictly parse a top-level JSON object file from disk."""
    return load_strict_json_object_bytes(path.read_bytes(), source_name=str(path), reject_bom=reject_bom)


def load_structured_file(path: Path, *, reject_bom: bool = True, strict: bool = True) -> Any:
    """Read and parse a YAML or JSON file from disk."""
    raw = path.read_bytes()
    return load_structured_bytes(raw, source_name=str(path), reject_bom=reject_bom, strict=strict)


def parse_structured_text(
    raw: str,
    *,
    source_name: str = "<string>",
    strict: bool = True,
) -> Any:
    """Parse JSON (optionally preceded by `#` lines) or YAML text into Python objects."""
    lines = raw.splitlines()
    idx = 0
    while idx < len(lines):
        stripped = lines[idx].strip()
        if not stripped or stripped.startswith("#"):
            idx += 1
            continue
        break
    body = "\n".join(lines[idx:]).lstrip()
    if not body:
        return None
    if body.startswith(("{", "[")):
        try:
            pairs_hook = _reject_duplicate_json_pairs if strict else None
            return json.loads(
                body,
                parse_constant=reject_non_finite_json,
                parse_float=_reject_non_finite_json_float,
                object_pairs_hook=pairs_hook,
            )
        except (json.JSONDecodeError, ValueError) as exc:
            raise StructuredParseError(f"{source_name}: malformed JSON payload: {exc}") from exc
    loader_cls = _StrictSafeLoader if strict else _YAML_LOADER
    try:
        return _read_single_yaml(raw, loader_cls)
    except yaml.YAMLError as exc:
        raise StructuredParseError(f"{source_name}: malformed YAML payload: {exc}") from exc


def batch_load_structured(
    paths: Sequence[Path],
    *,
    max_workers: int = 8,
    reject_bom: bool = True,
) -> dict[Path, Any]:
    """Load multiple structured files concurrently via ThreadPoolExecutor."""
    if not paths:
        return {}

    def _one(p: Path) -> tuple[Path, Any]:
        return p, load_structured_file(p, reject_bom=reject_bom)

    out: dict[Path, Any] = {}
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        for p, parsed in pool.map(_one, paths):
            out[p] = parsed
    return out


def batch_sha256(paths: Sequence[Path], *, max_workers: int = 8) -> dict[Path, str]:
    """Compute SHA-256 digests for multiple files concurrently via ThreadPoolExecutor."""
    if not paths:
        return {}

    def _one(p: Path) -> tuple[Path, str]:
        return p, sha256_file(p)

    out: dict[Path, str] = {}
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        for p, digest in pool.map(_one, paths):
            out[p] = digest
    return out
