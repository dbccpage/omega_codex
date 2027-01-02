"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from omega_engine_pfp.domain.documentation_integrity.models import (
    DocumentationCommand,
    IntegrityRequest,
    InventoryOptions,
    ValidateOptions,
)
from omega_engine_pfp.use_cases.documentation_integrity import DocumentationIntegrityService

from .domain import SCRIPT_PATH, find_repo_root
from .runtime import ConsoleOutput, HostDocumentationGateway, LocalFileSystem, SystemClock

# ==============================================================================
# CLI Constants
# ==============================================================================

# Subcommand names & parser dispatch
SUBCOMMAND_INVENTORY = "inventory"
SUBCOMMAND_VALIDATE = "validate"
DEST_COMMAND = "command"
ACTION_STORE_TRUE = "store_true"

# Content scope choices & defaults
SCOPE_GOVERNED = "governed"
SCOPE_ALL = "all"
CONTENT_SCOPE_CHOICES = (SCOPE_GOVERNED, SCOPE_ALL)
DEFAULT_CONTENT_SCOPE = SCOPE_GOVERNED

# Command-line option flags
FLAG_REPO_ROOT = "--repo-root"
FLAG_CHECK = "--check"
FLAG_REFRESH_ARCHIVE_LOCK = "--refresh-archive-lock"
FLAG_REFRESH_EDUCATION_LOCK = "--refresh-education-lock"
FLAG_CONTENT_SCOPE = "--content-scope"
FLAG_STRICT_CONTENT = "--strict-content"
FLAG_REQUIRE_EDUCATION_COPIES = "--require-education-copies"
FLAG_REQUIRE_LLMS = "--require-llms"
FLAG_REQUIRE_ARCHIVE_RECORDS = "--require-archive-records"
FLAG_CHANGED_BASE = "--changed-base"
FLAG_CHANGED_CONTENT = "--changed-content"
FLAG_CHECK_ARCHIVE = "--check-archive"
FLAG_CHECK_EDUCATION_LOCK = "--check-education-lock"
FLAG_JSON_REPORT = "--json-report"

# CLI help strings
HELP_REPO_ROOT = "Repository root; inferred by default."
HELP_INVENTORY_PARSER = "Generate provenance ledger and locks."
HELP_CHECK = "Read-only validation shortcut."
HELP_REFRESH_ARCHIVE_LOCK = (
    "Allow an approved raw-archive lock refresh; never use for an accidental archive edit."
)
HELP_REFRESH_EDUCATION_LOCK = "Allow an approved curriculum-source lock refresh."
HELP_VALIDATE_PARSER = "Read-only integrity validation."
HELP_CONTENT_SCOPE = "Validate opted-in canonical pages, or all non-raw Markdown pages."
HELP_STRICT_CONTENT = (
    "Require frontmatter, links, visual descriptions, and encoding health across all canonical Markdown."
)
HELP_REQUIRE_EDUCATION_COPIES = (
    "Fail while any declared byte-preserved curriculum copy is pending."
)
HELP_REQUIRE_LLMS = "Fail unless a scope-safe llms.txt is present."
HELP_REQUIRE_ARCHIVE_RECORDS = (
    "Fail unless every raw archive file has a hash-matched reader record."
)
HELP_CHANGED_BASE = (
    "Git base revision; changed code requires a documentation mapping update or exemption."
)
HELP_CHANGED_CONTENT = (
    "With --changed-base, require the full canonical-content contract for every changed Markdown page."
)
HELP_JSON_REPORT = "Optional JSON report path."

# Output prefixes
ERR_PREFIX = "ERROR: "


def _inventory_parser(subcommands: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    inventory = subcommands.add_parser(SUBCOMMAND_INVENTORY, help=HELP_INVENTORY_PARSER)
    inventory.add_argument(FLAG_CHECK, action=ACTION_STORE_TRUE, help=HELP_CHECK)
    inventory.add_argument(
        FLAG_REFRESH_ARCHIVE_LOCK,
        action=ACTION_STORE_TRUE,
        help=HELP_REFRESH_ARCHIVE_LOCK,
    )
    inventory.add_argument(
        FLAG_REFRESH_EDUCATION_LOCK,
        action=ACTION_STORE_TRUE,
        help=HELP_REFRESH_EDUCATION_LOCK,
    )


def _validate_parser(subcommands: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    validate_parser = subcommands.add_parser(SUBCOMMAND_VALIDATE, help=HELP_VALIDATE_PARSER)
    validate_parser.add_argument(
        FLAG_CONTENT_SCOPE,
        choices=CONTENT_SCOPE_CHOICES,
        default=DEFAULT_CONTENT_SCOPE,
        help=HELP_CONTENT_SCOPE,
    )
    validate_parser.add_argument(
        FLAG_STRICT_CONTENT,
        action=ACTION_STORE_TRUE,
        help=HELP_STRICT_CONTENT,
    )
    validate_parser.add_argument(
        FLAG_REQUIRE_EDUCATION_COPIES,
        action=ACTION_STORE_TRUE,
        help=HELP_REQUIRE_EDUCATION_COPIES,
    )
    validate_parser.add_argument(
        FLAG_REQUIRE_LLMS,
        action=ACTION_STORE_TRUE,
        help=HELP_REQUIRE_LLMS,
    )
    validate_parser.add_argument(
        FLAG_REQUIRE_ARCHIVE_RECORDS,
        action=ACTION_STORE_TRUE,
        help=HELP_REQUIRE_ARCHIVE_RECORDS,
    )
    validate_parser.add_argument(
        FLAG_CHANGED_BASE,
        help=HELP_CHANGED_BASE,
    )
    validate_parser.add_argument(
        FLAG_CHANGED_CONTENT,
        action=ACTION_STORE_TRUE,
        help=HELP_CHANGED_CONTENT,
    )
    validate_parser.add_argument(FLAG_CHECK_ARCHIVE, action=ACTION_STORE_TRUE, help=argparse.SUPPRESS)
    validate_parser.add_argument(
        FLAG_CHECK_EDUCATION_LOCK, action=ACTION_STORE_TRUE, help=argparse.SUPPRESS
    )
    validate_parser.add_argument(FLAG_JSON_REPORT, help=HELP_JSON_REPORT)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        FLAG_REPO_ROOT, type=Path, default=None, help=HELP_REPO_ROOT
    )
    subcommands = parser.add_subparsers(dest=DEST_COMMAND, required=True)
    _inventory_parser(subcommands)
    _validate_parser(subcommands)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        repo_root = args.repo_root.resolve() if args.repo_root else find_repo_root(SCRIPT_PATH)
    except (OSError, ValueError, RuntimeError) as error:
        print(f"{ERR_PREFIX}{error}", file=sys.stderr)
        return 1
    command = DocumentationCommand(args.command)
    if command is DocumentationCommand.INVENTORY:
        options = InventoryOptions(
            check=args.check,
            refresh_archive_lock=args.refresh_archive_lock,
            refresh_education_lock=args.refresh_education_lock,
            json_report=getattr(args, "json_report", None),
        )
    else:
        options = ValidateOptions(
            content_scope=args.content_scope,
            strict_content=args.strict_content,
            require_education_copies=args.require_education_copies,
            require_llms=args.require_llms,
            require_archive_records=args.require_archive_records,
            changed_base=args.changed_base,
            changed_content=args.changed_content,
            json_report=args.json_report,
        )
    output = ConsoleOutput()
    service = DocumentationIntegrityService(
        HostDocumentationGateway(output, LocalFileSystem()), SystemClock()
    )
    result = service.execute(IntegrityRequest(command, repo_root, options))
    if result.is_err:
        print(f"{ERR_PREFIX}{result.unwrap_err().message}", file=sys.stderr)
        return 1
    return result.unwrap().exit_code
