"""Paper creation, local review, and deposit preparation."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from ..domain.rules.ports import PaperRulesUnavailableError
from ..use_cases.deposit_preflight import DepositPreflightReceipt, check_paper_deposit_preflight
from ..use_cases.paper_edition.scaffold import align_paper_package, scaffold_paper_package


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Omega Codex paper authoring and deposit preflight")
    commands = parser.add_subparsers(dest="command", required=True)

    edition = commands.add_parser("edition", help="Create, rebuild, or review a paper package")
    editions = edition.add_subparsers(dest="edition", required=True)
    scaffold = editions.add_parser("scaffold", help="Create a package from the recovered kit")
    scaffold.add_argument("--dest", type=Path, required=True)
    scaffold.add_argument("--slug", required=True)
    scaffold.add_argument("--title", required=True)
    scaffold.add_argument("--layer", default="FOC")
    scaffold.add_argument("--subtitle")
    scaffold.add_argument("--date")
    align = editions.add_parser("align", help="Add missing kit files to a paper package")
    align.add_argument("--paper-path", type=Path, required=True)

    rebuild = editions.add_parser("rebuild", help="Regenerate figures, Lean census, PDF, and deposit artifacts")
    rebuild.add_argument("--paper-path", type=Path, required=True)
    rebuild.add_argument("--verbose", action="store_true")
    build = editions.add_parser("build-copy", help="Rebuild a copy of a paper package and hash its outputs")
    build.add_argument("--paper-path", type=Path, required=True)
    build.add_argument("--build-dir", type=Path, required=True, help="New directory outside the paper package")
    build.add_argument("--verbose", action="store_true")
    for name, description in (
        ("verify", "Run the seven-stage local paper review"),
        ("republication-gate", "Run the 52-point republication checklist"),
        ("publish", "Rebuild and prepare a local receipt for author sign-off"),
        ("swarm-review", "Run paper review through a configured Anomalon Woland runtime"),
    ):
        command = editions.add_parser(name, help=description)
        command.add_argument("--paper-path", type=Path, required=True)
        command.add_argument("--output", type=Path, help="New receipt path outside the paper package")
        if name in ("republication-gate", "publish"):
            command.add_argument("--evidence", type=Path, help="Optional hash-bound evidence bundle")
        if name == "swarm-review":
            command.add_argument("--runtime-root", type=Path, required=True, help="Anomalon runtime checkout")
            command.add_argument("--runtime-python", type=Path, required=True, help="Interpreter with Woland dependencies")
            command.add_argument("--id", default="P001", help="Paper ID")
            command.add_argument("--ledger", type=Path, help="Explicit claim ledger")

    preflight = commands.add_parser("preflight", help="Evaluate local deposit envelope checks")
    preflight.add_argument("--paper-path", type=Path, required=True)
    args = parser.parse_args(argv)

    if args.command == "preflight":
        try:
            receipt = check_paper_deposit_preflight(args.paper_path)
        except (PaperRulesUnavailableError, OSError) as error:
            receipt = DepositPreflightReceipt(
                status="BLOCKED", paper_path=str(args.paper_path.absolute()),
                errors=(str(error),), warnings=(), metrics={},
            )
        print(receipt.to_markdown())
        return 0 if receipt.status == "PASS" else 1

    try:
        if args.edition == "scaffold":
            changes = scaffold_paper_package(
                args.dest, args.slug, args.title, args.layer, args.subtitle, args.date,
            )
            print(f"Created {len(changes)} files in {args.dest}")
        elif args.edition == "align":
            changes = align_paper_package(args.paper_path)
            for change in changes:
                print(change)
            print(f"Added {len(changes)} files in {args.paper_path}")
        elif args.edition == "build-copy":
            from ..use_cases.paper_edition.build_copy import build_copy

            receipt = build_copy(args.paper_path, args.build_dir, args.verbose)
            print(json.dumps(receipt, indent=2))
            return 0 if receipt["success"] else 1
        else:
            from ..use_cases.paper_edition.cli import run_lifecycle

            return run_lifecycle(args)
    except (OSError, ValueError, PaperRulesUnavailableError) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0
