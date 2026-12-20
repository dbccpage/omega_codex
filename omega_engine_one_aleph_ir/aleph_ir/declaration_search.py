"""Find LeanExplore leads and link names to an Aleph declaration audit."""

from __future__ import annotations

import argparse
import asyncio
from importlib.metadata import version
import json
import os
from pathlib import Path
import sys

from .declaration_audit import SCHEMA

SEARCH_VERSION = "0.4.3"


def audited_names(report: dict) -> dict[str, list[dict]]:
    """Index exact names in successful graphs with their context and role."""
    if report.get("schema") != SCHEMA:
        raise ValueError(f"Expected an audit report with schema {SCHEMA}")
    entries: dict[str, set[tuple[str, str, str | None]]] = {}
    for group in report["groups"]:
        graph = group["graph"]
        if graph["status"] != "complete":
            continue
        for module in graph["result"]:
            for decl in module["declarations"]:
                entries.setdefault(decl["name"], set()).add(
                    (group["name"], "declaration", module["module"]))
                for role in ("signature", "proof", "value"):
                    for dependency in decl[role]:
                        entries.setdefault(dependency["name"], set()).add(
                            (group["name"], role, dependency["module"]))
    return {
        name: [{"group": group, "role": role, "module": module}
               for group, role, module in sorted(items, key=lambda row: (row[0], row[1], row[2] or ""))]
        for name, items in entries.items()
    }


def search_receipt(response, names: dict[str, list[dict]], limit: int) -> dict:
    """Retain provider ranks and exact-name leads for later local replay."""
    leads = []
    for rank, item in enumerate(response.results[:limit], start=1):
        name = item.primary_declaration.lean_name
        leads.append({
            "rank": rank,
            "provider_id": item.id,
            "name": name,
            "source_file": item.source_file,
            "line": item.range_start_line,
            "statement": item.statement_text,
            "audit_name_matches": names.get(name, []) if name is not None else [],
        })
    return {
        "schema": "aleph-ir-declaration-search/v1",
        "provider": "lean-xplore",
        "client_version": SEARCH_VERSION,
        "query": response.query,
        "packages": response.packages_applied or [],
        "provider_result_count": len(response.results),
        "leads": leads,
        "authority_effect": "None",
    }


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
    raise SystemExit(main())
