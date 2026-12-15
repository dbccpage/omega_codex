"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

try:
    import yaml
except ModuleNotFoundError:
    yaml = None

import re
from pathlib import Path
from typing import Any

from omega_engine_pfp.domain.documentation_integrity.models import (
    DocumentationPaths,
    FindingLedger,
    InventoryOptions,
    ValidateOptions,
)
from omega_engine_pfp.domain.documentation_integrity.policies import (
    extension_kind as extension_kind,
)
from omega_engine_pfp.domain.documentation_integrity.policies import (
    is_document_relative_path as is_document_relative_path,
)

SCRIPT_PATH = Path(__file__).resolve()


class IntegrityError(RuntimeError):
    """Raised for a configuration or generated-manifest contract violation."""


def _load_domain_constants() -> dict[str, Any]:
    if yaml is None:
        raise IntegrityError("PyYAML is required to load domain_constants.yaml")
    constants_path = SCRIPT_PATH.parent / "domain_constants.yaml"
    try:
        content = constants_path.read_text(encoding="utf-8")
        loaded = yaml.safe_load(content)
        if not isinstance(loaded, dict):
            raise IntegrityError(f"Invalid domain constants file: {constants_path}")
        return loaded
    except Exception as error:
        raise IntegrityError(f"Failed to load domain constants from {constants_path}: {error}") from error


_CONSTANTS = _load_domain_constants()


def get_documentation_paths(repo_root: Path | None = None) -> DocumentationPaths:
    """Construct an immutable DocumentationPaths context from a repository root."""
    if repo_root is not None:
        root = repo_root.resolve()
    else:
        root = next(
            (
                p
                for p in SCRIPT_PATH.parents
                if (p / _CONSTANTS["git_dir_name"]).exists()
                or (p / _CONSTANTS["education_dir_name"]).is_dir()
            ),
            SCRIPT_PATH.parents[2],
        )
    return DocumentationPaths.from_repo_root(
        root,
        doc_root_parts=tuple(_CONSTANTS["doc_root_parts"]),
        meta_root_dir=str(_CONSTANTS["meta_root_dir"]),
        contract_filename=str(_CONSTANTS["contract_filename"]),
        exemptions_filename=str(_CONSTANTS["exemptions_filename"]),
        ledger_filename=str(_CONSTANTS["ledger_filename"]),
        migration_map_filename=str(_CONSTANTS["migration_map_filename"]),
        education_lock_filename=str(_CONSTANTS["education_lock_filename"]),
        archive_lock_filename=str(_CONSTANTS["archive_lock_filename"]),
        active_path_map_parts=tuple(_CONSTANTS["active_path_map_parts"]),
        archive_manifest_parts=("archive", "records", "manifest.jsonl"),
        llms_filename="llms.txt",
    )


_DEFAULT_PATHS = get_documentation_paths()
_REPO = _DEFAULT_PATHS.repo_root

DOC_ROOT = _DEFAULT_PATHS.doc_root
META_ROOT = _DEFAULT_PATHS.meta_root
CONTRACT_PATH = _DEFAULT_PATHS.contract_path
EXEMPTIONS_PATH = _DEFAULT_PATHS.exemptions_path
LEDGER_PATH = _DEFAULT_PATHS.ledger_path
MIGRATION_MAP_PATH = _DEFAULT_PATHS.migration_map_path
EDUCATION_LOCK_PATH = _DEFAULT_PATHS.education_lock_path
ARCHIVE_LOCK_PATH = _DEFAULT_PATHS.archive_lock_path
ACTIVE_PATH_MAP_PATH = _DEFAULT_PATHS.active_path_map_path
ARCHIVE_MANIFEST_PATH = _DEFAULT_PATHS.archive_manifest_path
LLMS_PATH = _DEFAULT_PATHS.llms_path
SHA256_CHUNK_SIZE = int(_CONSTANTS["sha256_chunk_size"])
MARKDOWN_SUFFIXES = set(_CONSTANTS["markdown_suffixes"])
MOJIBAKE_MARKERS = tuple(_CONSTANTS["mojibake_markers"])
MAPPING_STATUSES = set(_CONSTANTS["mapping_statuses"])

IMAGE_LINK_RE = re.compile(_CONSTANTS["image_link_pattern"])
INLINE_LINK_RE = re.compile(_CONSTANTS["inline_link_pattern"])
HTML_IMAGE_RE = re.compile(_CONSTANTS["html_image_pattern"], re.IGNORECASE)
HEADING_RE = re.compile(_CONSTANTS["heading_pattern"])
HTML_ANCHOR_RE = re.compile(_CONSTANTS["html_anchor_pattern"], re.IGNORECASE)

Findings = FindingLedger


def find_repo_root(start: Path) -> Path:
    for candidate in (start, *start.parents):
        if (candidate / _CONSTANTS["git_dir_name"]).exists():
            return candidate
    raise IntegrityError(f"Could not find a Git repository above {start}")


def repo_relative(repo_root: Path, path: Path) -> str:
    return path.resolve().relative_to(repo_root.resolve()).as_posix()


def absolute_repo_path(repo_root: Path, relative_path: str) -> Path:
    return repo_root.joinpath(*relative_path.split("/"))


def source_root_paths(contract: dict[str, Any]) -> list[str]:
    path_key = _CONSTANTS["path_key"]
    return [
        entry[path_key].rstrip("/")
        for entry in contract[_CONSTANTS["source_roots_key"]]
    ]


def root_for_path(contract: dict[str, Any], source_path: str) -> dict[str, Any]:
    path_key = _CONSTANTS["path_key"]
    candidates = [
        entry
        for entry in contract[_CONSTANTS["source_roots_key"]]
        if source_path == entry[path_key]
        or source_path.startswith(entry[path_key].rstrip("/") + "/")
    ]
    if not candidates:
        raise IntegrityError(f"No source root owns {source_path}")
    return max(candidates, key=lambda entry: len(entry[path_key]))


def is_control_artifact(contract: dict[str, Any], source_path: str) -> bool:
    return source_path in set(contract[_CONSTANTS["generated_control_artifacts_key"]])


def copy_set_for_path(contract: dict[str, Any], source_path: str) -> dict[str, Any] | None:
    prefix_key = _CONSTANTS["source_prefix_key"]
    for copy_set in contract[_CONSTANTS["education_copy_sets_key"]]:
        prefix = copy_set[prefix_key].rstrip("/")
        if source_path.startswith(prefix + "/"):
            return copy_set
    return None


def planned_asset_destination(relative: str) -> str:
    readme = _CONSTANTS["readme_filename"]
    parent = relative.rsplit("/", 1)[0] if "/" in relative else ""
    return f"{parent}/{readme}" if parent else readme
