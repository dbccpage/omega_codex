#!/usr/bin/env python3
"""CLI interface for PR Audit Campaign verification and refutation operations."""

from __future__ import annotations

import argparse
import json
import sys

from ...controllers.pr_audit_controller import PrAuditController


def _ensure_utf8_stdout() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def main(
    argv: list[str] | None = None,
    controller: PrAuditController | None = None,
) -> int:
    _ensure_utf8_stdout()
    parser = argparse.ArgumentParser(
        prog="cli_pr_audit",
        description="PR Audit Campaign Verification and Refutation CLI",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    # Subcommand: verify-consensus
    vc_parser = subparsers.add_parser(
        "verify-consensus", help="Run consensus verification across nodes"
    )
    vc_parser.add_argument("--campaign-id", required=True, help="Campaign identifier")
    vc_parser.add_argument("--pr-number", type=int, required=True, help="PR number")
    vc_parser.add_argument(
        "--target-digest", required=True, help="Target 64-hex SHA-256 digest"
    )
    vc_parser.add_argument(
        "--node", action="append", dest="nodes", required=True, help="Node identifier"
    )
    vc_parser.add_argument(
        "--quorum",
        type=float,
        default=0.67,
        help="Required quorum fraction (default: 0.67)",
    )

    args = parser.parse_args(argv)
    controller = controller or PrAuditController()

    if args.command == "verify-consensus":
        result = controller.run_consensus_verification(
            campaign_id=args.campaign_id,
            pr_number=args.pr_number,
            target_digest=args.target_digest,
            node_ids=args.nodes,
            quorum_fraction=args.quorum,
        )
        print(json.dumps(result, indent=2))
        return 0 if result.get("status") == "VERIFIED" else 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
