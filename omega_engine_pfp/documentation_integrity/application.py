"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any

from .configuration import read_jsonl
from .content_validation import ContentSelection, check_content, check_llms
from .domain import DocumentationPaths, Findings, IntegrityError, get_documentation_paths
from .drift_validation import (
    check_changed_education_source,
    check_changed_raw_archive,
    check_source_drift,
)
from .inventory import collect_inventory
from .ledger_validation import (
    check_archive_lock,
    check_archive_record_coverage,
    check_destination_targets,
    check_education_lock,
    check_ledger,
    check_migration_map,
)

# ==============================================================================
# Application Constants
# ==============================================================================

ERR_MISSING_LEDGER = "Missing source-ledger.jsonl; run inventory"
CONTENT_SCOPE_ALL = "all"


def validate(
    repo_root: Path,
    contract: dict[str, Any],
    args: Any,
    paths: DocumentationPaths | None = None,
) -> Findings:
    doc_paths = paths if paths is not None else get_documentation_paths(repo_root)
    findings = Findings()
    if not doc_paths.ledger_path.exists():
        findings.error(ERR_MISSING_LEDGER)
        return findings
    try:
        rows = read_jsonl(doc_paths.ledger_path)
        current = collect_inventory(repo_root, contract, paths=doc_paths)
        check_ledger(rows, current, contract, findings)
        check_destination_targets(repo_root, rows, contract, findings)
        check_migration_map(rows, findings, paths=doc_paths)
        check_archive_lock(current, contract, findings, paths=doc_paths)
        require_archive_records = getattr(args, "require_archive_records", False)
        check_archive_record_coverage(
            current, contract, findings, required=require_archive_records, paths=doc_paths
        )
        require_education_copies = getattr(args, "require_education_copies", False)
        check_education_lock(
            current,
            repo_root,
            contract,
            findings,
            require_copies=require_education_copies,
            paths=doc_paths,
        )
        strict_content = getattr(args, "strict_content", False)
        content_scope = getattr(args, "content_scope", "governed")
        scope = CONTENT_SCOPE_ALL if strict_content else content_scope
        changed_base = getattr(args, "changed_base", None)
        changed_content = getattr(args, "changed_content", False)
        check_content(
            repo_root,
            contract,
            findings,
            ContentSelection(
                scope,
                changed_base,
                changed_content,
            ),
        )
        require_llms = getattr(args, "require_llms", False)
        check_llms(repo_root, contract, findings, required=require_llms, paths=doc_paths)
        if changed_base:
            check_changed_raw_archive(repo_root, contract, changed_base, findings)
            check_changed_education_source(repo_root, contract, changed_base, findings)
            check_source_drift(
                repo_root, rows, contract, changed_base, findings, paths=doc_paths
            )
    except IntegrityError as error:
        findings.error(str(error))
    return findings
