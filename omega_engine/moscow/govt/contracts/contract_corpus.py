"""Contract corpus loader for the Python omega_contracts mirror.

This is the practical QA surface over the mirrored YAML/Markdown corpus. It
is deliberately evidence-only: loading or validating a contract document does
not promote authority.
"""

from __future__ import annotations

import hashlib
import json
from collections import Counter
from dataclasses import field
from enum import Enum
from pathlib import Path
from typing import Any, Iterable, Mapping

from pydantic import ConfigDict
from pydantic.dataclasses import dataclass

PACKAGE_ROOT = Path(__file__).resolve().parent
CONTRACT_CORPUS_ROOT = PACKAGE_ROOT
OPERATIONAL_CORPUS_ROOTS = tuple(PACKAGE_ROOT / name for name in (
    "contract_governance", "contracts_base", "contracts_oe",
    "contracts_oeos",
))
OPERATIONAL_REGISTRY_PATH = (
    PACKAGE_ROOT / "contracts_oeos/oeos_contract_registry.v1.json"
)
MIRROR_MANIFEST_PATH = PACKAGE_ROOT / "MIRROR_MANIFEST.json"
MAX_DOCUMENT_BYTES = 4 * 1024 * 1024
MAX_YAML_DEPTH = 64
MAX_YAML_EVENTS = 100_000

FILE_V1_AUTHORITY_EFFECTS = frozenset({
    "none", "evidence_only", "fact_only", "diagnostic_only", "requires_evaluator",
    "requests_decision", "authorizes_transition", "state_transition",
})

REQUIRED_FILE_CONTRACT_FIELDS = (
    "schema_version",
    "contract_id",
    "crate",
    "file",
    "role",
    "status",
    "authority_effect",
)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class CorpusItem:
    path: Path
    relpath: str
    sha256: str
    text: str
    parsed: Mapping[str, Any] | None = None
    parse_error: str | None = None
    digest_scope: str = "FULL_DOCUMENT"
    bytes_observed: int = 0


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class CorpusDocumentDisposition:
    """Inventory classification is never operational-validation credit."""

    relpath: str
    schema_version: str | None
    disposition: str
    document_kind: str = "UNCLASSIFIED"
    validation_state: str = "NOT_VALIDATED"
    validator_id: str | None = None


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class ContractValidationIssue:
    relpath: str
    severity: str
    code: str
    message: str


class CorpusValidationStatus(str, Enum):
    INVALID = "INVALID"
    INCOMPLETE = "INCOMPLETE"
    COMPLETE = "COMPLETE"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class ContractValidationReport:
    total_documents: int
    checked_yaml: int
    issues: tuple[ContractValidationIssue, ...] = field(default_factory=tuple)
    dispositions: tuple[CorpusDocumentDisposition, ...] = field(default_factory=tuple)

    @property
    def status(self) -> CorpusValidationStatus:
        if any(issue.severity == "error" for issue in self.issues):
            return CorpusValidationStatus.INVALID
        required_states = {
            "OPERATIONAL_CONTRACT": "OPERATIONALLY_VALIDATED",
            "REFERENCE": "REFERENCE_CLASSIFICATION_VALIDATED",
            "REGISTRY": "REGISTRY_VALIDATED",
        }
        operational = [item for item in self.dispositions if item.document_kind == "OPERATIONAL_CONTRACT"]
        complete = bool(operational) and all(
            item.validation_state == required_states.get(item.document_kind)
            for item in self.dispositions
        ) and all(item.validator_id is not None and bool(item.validator_id.strip()) for item in operational)
        return CorpusValidationStatus.COMPLETE if complete else CorpusValidationStatus.INCOMPLETE

    def summary_dict(self) -> dict[str, Any]:
        return {
            "total_documents": self.total_documents,
            "checked_yaml": self.checked_yaml,
            "errors": sum(1 for issue in self.issues if issue.severity == "error"),
            "warnings": sum(1 for issue in self.issues if issue.severity == "warning"),
            "status": self.status.value,
            "authority_effect": "None",
            "disposition_counts": dict(sorted(Counter(
                item.disposition for item in self.dispositions
            ).items())),
            "operationally_validated": sum(
                item.document_kind == "OPERATIONAL_CONTRACT" and item.validation_state == "OPERATIONALLY_VALIDATED"
                for item in self.dispositions
            ),
        }


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def corpus_paths(
    root: Path | None = None,
    suffixes: tuple[str, ...] = (".yaml", ".yml", ".md"),
) -> tuple[Path, ...]:
    if root is not None and root.resolve() == PACKAGE_ROOT.resolve():
        root = None
    if root is not None:
        if not root.exists():
            raise ValueError(f"CORPUS_ROOT_MISSING: {root}")
        bases = [root]
    else:
        bases = list(OPERATIONAL_CORPUS_ROOTS)
    found: list[Path] = []
    for base in bases:
        if not base.is_dir():
            raise ValueError(f"CORPUS_ROOT_MISSING: {base}")
        found.extend(
            p for p in base.rglob("*") if p.is_file() and p.suffix.lower() in suffixes
        )
    if root is None:
        if not OPERATIONAL_REGISTRY_PATH.is_file():
            raise ValueError(f"CORPUS_REGISTRY_MISSING: {OPERATIONAL_REGISTRY_PATH}")
        found.append(OPERATIONAL_REGISTRY_PATH)
    if len(found) != len(set(found)):
        raise ValueError("DUPLICATE_CORPUS_PATH")
    if not found:
        raise ValueError("EMPTY_CORPUS_SCOPE")
    return tuple(sorted(found, key=lambda path: path.as_posix().encode("utf-8")))


def load_manifest() -> tuple[Mapping[str, Any], ...]:
    if not MIRROR_MANIFEST_PATH.exists():
        return ()
    payload = json.loads(MIRROR_MANIFEST_PATH.read_text(encoding="utf-8-sig"))
    if isinstance(payload, Mapping) and isinstance(payload.get("files"), list):
        return tuple(payload["files"])
    if isinstance(payload, list):
        return tuple(payload)
    return ()


def _parse_yaml(text: str) -> Mapping[str, Any] | None:
    import yaml

    depth = 0
    for count, event in enumerate(yaml.parse(text), 1):
        if count > MAX_YAML_EVENTS:
            raise ValueError("YAML_EVENT_LIMIT_REFUSED")
        if isinstance(event, yaml.events.AliasEvent) or getattr(event, "anchor", None) or getattr(event, "tag", None):
            raise ValueError("YAML_ALIAS_ANCHOR_OR_TAG_REFUSED")
        if isinstance(event, (yaml.events.MappingStartEvent, yaml.events.SequenceStartEvent)):
            depth += 1
            if depth > MAX_YAML_DEPTH:
                raise ValueError("YAML_DEPTH_REFUSED")
        elif isinstance(event, (yaml.events.MappingEndEvent, yaml.events.SequenceEndEvent)):
            depth -= 1

    class UniqueKeyLoader(yaml.SafeLoader):
        def construct_mapping(self, node, deep=False):
            seen = set()
            for key_node, _ in node.value:
                key = self.construct_object(key_node, deep=deep)
                if not isinstance(key, str):
                    raise ValueError("YAML_STRING_KEY_REQUIRED")
                if key in seen:
                    raise ValueError(f"DUPLICATE_YAML_KEY: {key!r} at line {key_node.start_mark.line + 1}")
                seen.add(key)
            self.flatten_mapping(node)
            return super().construct_mapping(node, deep=deep)

    loaded = yaml.load(text, Loader=UniqueKeyLoader)
    if not isinstance(loaded, Mapping):
        raise ValueError("YAML_MAPPING_REQUIRED")
    return loaded


def load_corpus_item(path: Path, *, display_root: Path | None = None) -> CorpusItem:
    with path.open("rb") as source:
        raw = source.read(MAX_DOCUMENT_BYTES + 1)
    return corpus_item_from_bytes(path, raw, display_root=display_root)


def corpus_item_from_bytes(
    path: Path, raw: bytes, *, display_root: Path | None = None,
) -> CorpusItem:
    """Dispatch supplied Git/transport bytes without opening the declared path.

    Use the same bounded parser as the filesystem loader. An oversized supplied
    buffer is truncated before digesting, and is never labelled a full digest.
    Parsing still confers no operational-validation credit.
    """
    if type(raw) is not bytes:
        raise TypeError("EXACT_DOCUMENT_BYTES_REQUIRED")
    raw = raw[:MAX_DOCUMENT_BYTES + 1]
    text, parsed, parse_error = "", None, None
    digest_scope = "FULL_DOCUMENT"
    try:
        if len(raw) > MAX_DOCUMENT_BYTES:
            digest_scope = "CONSUMED_PREFIX"
            raise ValueError(f"DOCUMENT_SIZE_REFUSED: limit={MAX_DOCUMENT_BYTES}; observed_prefix={len(raw)}; total_size_unobserved")
        text = raw.decode("utf-8", errors="strict")
        if text.startswith("\ufeff"):
            raise ValueError("UTF8_BOM_REFUSED")
        if path.suffix.lower() in {".yaml", ".yml"}:
            parsed = _parse_yaml(text)
        elif path.suffix.lower() == ".json":
            def unique_object(pairs):
                result = {}
                for key, value in pairs:
                    if key in result:
                        raise ValueError(f"DUPLICATE_JSON_KEY: {key!r}")
                    result[key] = value
                return result
            parsed = json.loads(text, object_pairs_hook=unique_object)
            if not isinstance(parsed, Mapping):
                raise ValueError("JSON_MAPPING_REQUIRED")
    except (ValueError, TypeError, ImportError, RecursionError) as error:
        parse_error = f"{type(error).__name__}: {error}"
        parsed = None
    except Exception as error:
        # PyYAML's marked errors need document identity in the returned report.
        # This is a named failed document, never a skipped or accepted contract.
        parse_error = f"DOCUMENT_PARSE_FAILED: {type(error).__name__}: {error}"
        parsed = None
    return CorpusItem(
        path=path,
        relpath=path.relative_to(display_root or PACKAGE_ROOT).as_posix(),
        sha256=sha256_bytes(raw),
        text=text,
        parsed=parsed,
        parse_error=parse_error,
        digest_scope=digest_scope,
        bytes_observed=len(raw),
    )


def iter_corpus_items(root: Path | None = None) -> Iterable[CorpusItem]:
    for path in corpus_paths(root):
        yield load_corpus_item(path, display_root=root)


def corpus_hash(root: Path | None = None) -> str:
    h = hashlib.sha256()
    for item in iter_corpus_items(root):
        if item.digest_scope != "FULL_DOCUMENT":
            raise ValueError(f"FULL_CORPUS_DIGEST_UNAVAILABLE: {item.relpath}")
        h.update(item.relpath.encode("utf-8"))
        h.update(b"\\0")
        h.update(item.sha256.encode("ascii"))
        h.update(b"\\n")
    return h.hexdigest()


def validate_file_contract_item(
    item: CorpusItem,
) -> tuple[ContractValidationIssue, ...]:
    """Partial file-v1 field check only; no source binding or enforcement credit."""
    if item.path.suffix.lower() not in {".yaml", ".yml"}:
        return (ContractValidationIssue(item.relpath, "error", "FILE_CONTRACT_YAML_REQUIRED", "A file contract must be YAML."),)
    if item.parsed is None:
        return (
            ContractValidationIssue(
                item.relpath,
                "error",
                "YAML_NOT_PARSED",
                item.parse_error or "YAML mapping could not be parsed; no validation credit.",
            ),
        )
    data = item.parsed
    schema_version = str(data.get("schema_version", ""))
    if schema_version != "omega.file_contract.v1":
        return (ContractValidationIssue(item.relpath, "error", "UNSUPPORTED_FILE_CONTRACT_SCHEMA", f"Expected omega.file_contract.v1, got {schema_version!r}."),)
    issues: list[ContractValidationIssue] = []
    for field_name in REQUIRED_FILE_CONTRACT_FIELDS:
        if field_name not in data:
            issues.append(
                ContractValidationIssue(
                    item.relpath,
                    "error",
                    "MISSING_FIELD",
                    f"Missing required field: {field_name}",
                )
            )
        elif not isinstance(data[field_name], str) or not data[field_name].strip():
            issues.append(ContractValidationIssue(
                item.relpath, "error", "NONEMPTY_STRING_REQUIRED",
                f"Field {field_name} must be a nonempty string.",
            ))
    if "title" not in data:
        issues.append(
            ContractValidationIssue(
                item.relpath,
                "warning",
                "MISSING_TITLE",
                "Missing optional title field accepted for current Rust corpus parity.",
            )
        )
    authority_effect = data.get("authority_effect")
    if not isinstance(authority_effect, str) or authority_effect not in FILE_V1_AUTHORITY_EFFECTS:
        issues.append(
            ContractValidationIssue(
                item.relpath,
                "error",
                "UNKNOWN_AUTHORITY_EFFECT",
                f"Unknown authority_effect: {authority_effect!r}",
            )
        )
    if data.get("customer_claim_allowed") is True and isinstance(authority_effect, str) and authority_effect in {
        "none",
        "evidence_only",
    }:
        issues.append(
            ContractValidationIssue(
                item.relpath,
                "warning",
                "CUSTOMER_CLAIM_WITH_LOW_AUTHORITY",
                "customer_claim_allowed is true but authority_effect is evidence-only or none.",
            )
        )
    return tuple(issues)


def validate_contract_corpus(root: Path | None = None) -> ContractValidationReport:
    items = tuple(iter_corpus_items(root))
    yaml_items = tuple(
        item for item in items if item.path.suffix.lower() in {".yaml", ".yml"}
    )
    issues: list[ContractValidationIssue] = []
    dispositions: list[CorpusDocumentDisposition] = []
    for item in items:
        schema = item.parsed.get("schema_version") if item.parsed else None
        schema = schema if isinstance(schema, str) else None
        if item.parse_error:
            state, code = "MALFORMED_DOCUMENT", "DOCUMENT_PARSE_FAILED"
            detail = item.parse_error
        elif item.path.suffix.lower() == ".md":
            state, code = "REFERENCE_REVIEW_REQUIRED", "REFERENCE_CLASSIFICATION_REQUIRED"
            detail = "Reference text is inventoried, not operational or proof-gate evidence."
        elif item.path.suffix.lower() == ".json":
            if schema != "omega.oeos.contract_registry.v1":
                state, code = "REGISTRY_SCHEMA_REFUSED", "REGISTRY_SCHEMA_REFUSED"
                detail = f"Expected omega.oeos.contract_registry.v1; got {schema!r}."
            else:
                state, code = "REGISTRY_REVIEW_REQUIRED", "REGISTRY_VALIDATOR_NOT_WIRED"
                detail = "Parsed registry bytes are not validation of their bindings or dependencies."
        elif schema in {"omega.contract.v1", "omega.contract.v2", "omega.file_contract.v1"}:
            if not item.path.name.endswith(".contract.yaml"):
                state, code = "NONCANONICAL_CONTRACT_PATH", "NONCANONICAL_CONTRACT_PATH"
                detail = "A recognized operational schema needs its canonical contract filename."
            elif not isinstance(item.parsed.get("contract_id"), str) or not item.parsed["contract_id"].strip():
                state, code = "CONTRACT_ENVELOPE_REFUSED", "CONTRACT_ID_MISSING"
                detail = "A recognized contract schema requires a nonempty string contract_id."
            elif schema == "omega.file_contract.v1":
                shape_issues = validate_file_contract_item(item)
                issues.extend(shape_issues)
                state = "FILE_V1_SHAPE_REFUSED" if any(i.severity == "error" for i in shape_issues) else "FILE_V1_STRUCTURAL_ONLY"
                code, detail = "OPERATIONAL_VALIDATOR_NOT_WIRED", "File fields do not establish source bindings or enforcement."
            else:
                state, code = "RECOGNIZED_UNVALIDATED", "OPERATIONAL_VALIDATOR_NOT_WIRED"
                detail = "Recognized schema has no operational validator wired at this consumer."
        else:
            state = "UNSUPPORTED_DOCUMENT_SCHEMA" if item.path.name.endswith(".contract.yaml") else "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED"
            code = state
            detail = f"Missing or unsupported schema {schema!r}; requires explicit dispatch or reference classification."
        if item.path.name.endswith(".contract.yaml") or schema in {"omega.contract.v1", "omega.contract.v2", "omega.file_contract.v1"}:
            kind = "OPERATIONAL_CONTRACT"
        elif item.path.suffix.lower() == ".md":
            kind = "REFERENCE"
        elif item.path.suffix.lower() == ".json":
            kind = "REGISTRY"
        else:
            kind = "UNCLASSIFIED"
        dispositions.append(CorpusDocumentDisposition(item.relpath, schema, state, kind))
        severity = "warning" if state in {
            "REFERENCE_REVIEW_REQUIRED", "REGISTRY_REVIEW_REQUIRED",
            "RECOGNIZED_UNVALIDATED", "FILE_V1_STRUCTURAL_ONLY",
            "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED",
        } else "error"
        issues.append(ContractValidationIssue(item.relpath, severity, code, detail))
    return ContractValidationReport(
        total_documents=len(items), checked_yaml=len(yaml_items), issues=tuple(issues),
        dispositions=tuple(dispositions),
    )





