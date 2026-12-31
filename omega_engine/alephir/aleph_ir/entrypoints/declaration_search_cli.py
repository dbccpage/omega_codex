"""CLI entrypoint for LeanExplore declaration search linked to local audits.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import asyncio
import json
import os
import sys
from importlib.metadata import version
from pathlib import Path

from ..use_cases.declaration_search import (
    SEARCH_VERSION,
    audited_names,
    search_receipt,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", help="Search text to send to the selected LeanExplore service")
    parser.add_argument("--audit", type=Path, help="Link exact declaration names to a local audit report")
    parser.add_argument("--base-url", help="API root of a configured LeanExplore server")
    parser.add_argument("--package", action="append", default=[])
    parser.add_argument("--limit", type=int, default=10)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.limit <= 0 or not args.query.strip():
        parser.error("provide a search query and a positive --limit")
    try:
        if version("lean-xplore") != SEARCH_VERSION:
            raise ValueError(f"Install lean-xplore=={SEARCH_VERSION} for this client")
        from httpx import HTTPError
        from lean_explore.api.client import Client
    except (ImportError, ValueError) as exc:
        print(f"LeanExplore is unavailable. Install lean-xplore=={SEARCH_VERSION}: {exc}", file=sys.stderr)
        return 2

    key = None if args.base_url else os.getenv("LEAN_EXPLORE_API_KEY")
    if args.base_url is None and not key:
        parser.error("set LEAN_EXPLORE_API_KEY for the hosted API or provide --base-url")
    try:
        names = audited_names(json.loads(args.audit.read_text(encoding="utf-8"))) if args.audit else {}
        client = Client(base_url=args.base_url.rstrip("/") if args.base_url else None, api_key=key)
        response = asyncio.run(client.search(args.query, package_filters=args.package or None))
        receipt = search_receipt(response, names, args.limit)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    except (HTTPError, OSError, ValueError, KeyError) as exc:
        print(f"LeanExplore search failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main))
