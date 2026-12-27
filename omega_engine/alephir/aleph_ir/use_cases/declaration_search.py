"""Find LeanExplore leads and link names to an Aleph declaration audit.

AuthorityEffect: None. Pure use-case logic (CLI lives in
`aleph_ir.entrypoints.declaration_search_cli`).
"""
from __future__ import annotations

from ..domain.schemas import DECLARATION_AUDIT_SCHEMA as SCHEMA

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
