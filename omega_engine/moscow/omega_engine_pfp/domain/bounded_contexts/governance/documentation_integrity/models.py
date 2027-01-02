"""Value objects for the documentation-integrity bounded context."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any


class DocumentationCommand(str, Enum):
    INVENTORY = "inventory"
    VALIDATE = "validate"


@dataclass(frozen=True, slots=True)
class IntegrityRefusal:
    code: str
    message: str
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class IntegrityRequest:
    command: DocumentationCommand
    repo_root: Any
    options: Any


@dataclass(frozen=True, slots=True)
class ExecutionReceipt:
    command: DocumentationCommand
    started_at: str
    exit_code: int
    error_count: int = 0
    warning_count: int = 0
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class DocumentationPaths:
    repo_root: Any
    doc_root: Any
    meta_root: Any
    contract_path: Any
    exemptions_path: Any
    ledger_path: Any
    migration_map_path: Any
    education_lock_path: Any
    archive_lock_path: Any
    active_path_map_path: Any
    archive_manifest_path: Any
    llms_path: Any

    @classmethod
    def from_repo_root(
        cls,
        repo_root: Any,
        doc_root_parts: tuple[str, ...] = ("omega_engine_education", "documentation"),
        meta_root_dir: str = "_meta",
        contract_filename: str = "documentation-contract.json",
        exemptions_filename: str = "source-exemptions.json",
        ledger_filename: str = "source-ledger.jsonl",
        migration_map_filename: str = "migration-map.json",
        education_lock_filename: str = "education-copy-lock.json",
        archive_lock_filename: str = "archive-lock.json",
        active_path_map_parts: tuple[str, ...] = ("migration", "active-path-map.json"),
        archive_manifest_parts: tuple[str, ...] = ("archive", "records", "manifest.jsonl"),
        llms_filename: str = "llms.txt",
    ) -> DocumentationPaths:
        root = repo_root.resolve()
        doc_root = root.joinpath(*doc_root_parts)
        meta_root = doc_root / meta_root_dir
        return cls(
            repo_root=root,
            doc_root=doc_root,
            meta_root=meta_root,
            contract_path=meta_root / contract_filename,
            exemptions_path=meta_root / exemptions_filename,
            ledger_path=meta_root / ledger_filename,
            migration_map_path=meta_root / migration_map_filename,
            education_lock_path=meta_root / education_lock_filename,
            archive_lock_path=meta_root / archive_lock_filename,
            active_path_map_path=doc_root.joinpath(*active_path_map_parts),
            archive_manifest_path=doc_root.joinpath(*archive_manifest_parts),
            llms_path=doc_root / llms_filename,
        )


@dataclass(frozen=True, slots=True)
class InventoryOptions:
    check: bool = False
    refresh_archive_lock: bool = False
    refresh_education_lock: bool = False
    json_report: str | None = None


@dataclass(frozen=True, slots=True)
class ValidateOptions:
    content_scope: str = "governed"
    strict_content: bool = False
    require_education_copies: bool = False
    require_llms: bool = False
    require_archive_records: bool = False
    changed_base: str | None = None
    changed_content: bool = False
    json_report: str | None = None


@dataclass(slots=True)
class FindingLedger:
    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    checks: list[str] = field(default_factory=list)

    def error(self, message: str) -> None:
        self.errors.append(message)

    def warning(self, message: str) -> None:
        self.warnings.append(message)

    def checked(self, message: str) -> None:
        self.checks.append(message)

    def as_dict(self) -> dict[str, Any]:
        return {
            "errors": self.errors,
            "warnings": self.warnings,
            "checks": self.checks,
            "ok": not self.errors,
        }
