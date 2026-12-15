#!/usr/bin/env python3
"""CLI interface for Omega Engine Swarm Control operations."""

from __future__ import annotations

import argparse
import json
import sys

from ...controllers.swarm_controller import SwarmController


def _ensure_utf8_stdout() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def main(
    argv: list[str] | None = None,
    controller: SwarmController | None = None,
) -> int:
    _ensure_utf8_stdout()
    parser = argparse.ArgumentParser(
        prog="cli_swarm_control",
        description="Swarm Control and Path Lease CLI",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    # Subcommand: lease
    lease_parser = subparsers.add_parser("lease", help="Request path lease allocation")
    lease_parser.add_argument(
        "--worker-id", required=True, help="Worker or agent identifier"
    )
    lease_parser.add_argument(
        "--path",
        action="append",
        dest="paths",
        required=True,
        help="Path pattern to claim",
    )
    lease_parser.add_argument(
        "--shared", action="store_true", help="Claim as shared rather than exclusive"
    )

    # Subcommand: validate-packet
    val_parser = subparsers.add_parser(
        "validate-packet", help="Validate a WorkPacket JSON payload"
    )
    val_parser.add_argument(
        "--file", required=True, help="Path to JSON file containing work packet"
    )

    args = parser.parse_args(argv)
    controller = controller or SwarmController()

    if args.command == "lease":
        result = controller.request_path_lease(
            worker_id=args.worker_id,
            path_patterns=args.paths,
            exclusive=not args.shared,
        )
        print(json.dumps(result, indent=2))
        return 0 if result.get("status") == "GRANTED" else 1

    elif args.command == "validate-packet":
        try:
            with open(args.file, "r", encoding="utf-8") as f:
                packet_data = json.load(f)
            result = controller.validate_packet(packet_data)
            print(json.dumps(result, indent=2))
            return 0 if result.get("valid") else 1
        except (OSError, json.JSONDecodeError) as exc:
            print(json.dumps({"valid": False, "error": str(exc)}, indent=2))
            return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
