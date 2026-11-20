"""Offline paper authoring and local deposit preflight."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from ..domain.rules.ports import PaperRulesUnavailableError
from ..use_cases.deposit_preflight import DepositPreflightReceipt, check_paper_deposit_preflight
from ..use_cases.paper_edition.scaffold import align_paper_package, scaffold_paper_package


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Omega Codex paper authoring and deposit preflight")
    commands = parser.add_subparsers(dest="command", required=True)

    edition = commands.add_parser("edition", help="Create or align a paper package")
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
        else:
            changes = align_paper_package(args.paper_path)
            for change in changes:
                print(change)
            print(f"Added {len(changes)} files in {args.paper_path}")
    except (OSError, ValueError) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0
