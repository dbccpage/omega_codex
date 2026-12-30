"""Pure domain services for G0 Atlas 25-file custody, 3-page pilot manifest, and thin heat-map reader.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result
from .reading_tabs import READING_TABS_CSS, READING_TABS_JS

ATLAS_25_MANIFEST: tuple[tuple[str, str, str], ...] = (
    ("PROVENANCE.json", "json", "External-source provenance register and digests."),
    ("README.md", "md", "Atlas entry points, edition notes, and regeneration instructions."),
    ("atlas.md", "md", "Narrative reconstruction prose."),
    ("atlas_change_log.md", "md", "Recorded edition and claim history."),
    ("atlas_claim_ledger.md", "md", "Claim register with primary, claim-specific, and context links."),
    ("atlas_claim_map.yaml", "yaml", "Reverse lookup from DAG node to ledger claim."),
    ("derivation_files.html", "html", "Interactive derivation file lookup."),
    ("derivation_files.tsv", "tsv", "Downloadable derivation file inventory table."),
    ("external_lean_sources.md", "md", "External Lean source credit and reuse policy."),
    ("reconstruction_distinction.tsv", "tsv", "R2 Distinction priced step table."),
    ("reconstruction_floor.tsv", "tsv", "R1 Floor priced step table."),
    ("reconstruction_information.tsv", "tsv", "R4 Information priced step table."),
    ("reconstruction_information_wall.pdf", "pdf", "R4 printable 36x24 companion wall."),
    ("reconstruction_information_wall.svg", "svg", "R4 interactive companion wall."),
    ("reconstruction_map.html", "html", "Interactive seven-rung reconstruction reading map."),
    ("reconstruction_map.svg", "svg", "Full seven-rung vector map with broken-step markers."),
    ("reconstruction_open.tsv", "tsv", "Historical open obligation register."),
    ("reconstruction_steps.tsv", "tsv", "Pictured step provenance and term supplier table."),
    ("reconstruction_succession.tsv", "tsv", "R3 Succession priced step table."),
    ("reconstruction_succession_wall.pdf", "pdf", "R3 printable 36x24 companion wall."),
    ("reconstruction_succession_wall.svg", "svg", "R3 interactive companion wall."),
    ("reconstruction_tfqm.tsv", "tsv", "Imported TFQM multi-input route graph."),
    ("reconstruction_wall.pdf", "pdf", "Overview printable 36x24 status wall."),
    ("reconstruction_wall.svg", "svg", "Overview linked status wall."),
    ("tfqm_migration.md", "md", "TFQM source edition and migration history."),
)

# Homes of the 25 files, newest first. Older entries let a pinned earlier revision still be read.
ATLAS_HOMES: tuple[str, ...] = (
    "atlas/000-ATLAS-DAG",
    "atlas/documentation/claims_and_dag",
    "atlas/documentation",
    "atlas",
)
ATLAS_HOME = ATLAS_HOMES[0]


def atlas_paths_at(path: str) -> tuple[str, ...]:
    """Candidate paths for an Atlas file at an earlier revision: the given path, then the older homes."""
    if not path.startswith(ATLAS_HOME + "/"):
        return (path,)
    name = path[len(ATLAS_HOME) + 1:]
    return tuple(f"{home}/{name}" for home in ATLAS_HOMES)

# Reference-maintenance files kept beside the 25. They are not part of the published Atlas.
ATLAS_MAINTENANCE_FILES: frozenset[str] = frozenset(
    {"REFERENCE_REPAIR_AUDIT.md", "REFERENCE_UPDATE_RECEIPT.md", "test_fixture.sh", "update_references.py"}
)

EXPECTED_FORMAT_COUNTS: dict[str, int] = {
    "html": 2,
    "svg": 4,
    "pdf": 3,
    "tsv": 8,
    "md": 6,
    "json": 1,
    "yaml": 1,
}

PILOT_CLAIM_IDS: tuple[str, ...] = ("DER-52", "DER-49", "OWE-3665")


@dataclass(frozen=True)
class AtlasFileRecord:
    filename: str
    format_kind: str
    capability_note: str
    byte_size: int
    sha256: str


@dataclass(frozen=True)
class Atlas25CustodyReport:
    edition_revision: str
    total_files: int
    format_counts: dict[str, int]
    files: tuple[AtlasFileRecord, ...]


def select_atlas_files(paths: Iterable[str]) -> tuple[str, list[str]]:
    """Return the Atlas home in a tree listing and its immediate files, without maintenance files.

    A home is recognised by `atlas.md`. A tree with none falls back to the files directly under `atlas/`.
    """
    known = set(paths)
    home = next((h for h in ATLAS_HOMES if f"{h}/atlas.md" in known), "atlas")
    prefix = home + "/"
    return home, sorted(
        p for p in known
        if p.startswith(prefix) and "/" not in p[len(prefix):] and p[len(prefix):] not in ATLAS_MAINTENANCE_FILES
    )


def verify_atlas_25_inventory(
    *,
    edition_revision: str,
    observed_files: Mapping[str, tuple[int, str]],
) -> Result[Atlas25CustodyReport, Refusal]:
    """Verify exact 25-file custody directly under the Atlas home (excluding `atlas/papers/`)."""
    expected_map = {name: (fmt, note) for name, fmt, note in ATLAS_25_MANIFEST}
    observed_names = set(observed_files.keys())
    expected_names = set(expected_map.keys())

    missing = sorted(expected_names - observed_names)
    unexpected = sorted(observed_names - expected_names)
    if missing or unexpected:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Atlas 25-file inventory mismatch: missing={missing}, unexpected={unexpected}",
            )
        )

    records: list[AtlasFileRecord] = []
    counts: dict[str, int] = {}
    for name in sorted(expected_names):
        byte_size, digest = observed_files[name]
        if byte_size <= 0 or len(digest) != 64:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Atlas file {name!r} has invalid byte_size ({byte_size}) or sha256 ({digest!r}).",
                )
            )
        fmt, note = expected_map[name]
        counts[fmt] = counts.get(fmt, 0) + 1
        records.append(
            AtlasFileRecord(
                filename=name,
                format_kind=fmt,
                capability_note=note,
                byte_size=byte_size,
                sha256=digest,
            )
        )

    if counts != EXPECTED_FORMAT_COUNTS or len(records) != 25:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Atlas 25-file format counts mismatch: got {counts}, expected {EXPECTED_FORMAT_COUNTS}.",
            )
        )

    return Ok(
        Atlas25CustodyReport(
            edition_revision=edition_revision,
            total_files=len(records),
            format_counts=dict(sorted(counts.items())),
            files=tuple(records),
        )
    )


def validate_pilot_source_manifest(manifest: Mapping[str, Any]) -> Result[dict[str, Any], Refusal]:
    """Validate strictly-three-page pilot manifest (`DER-52`, `DER-49`, `OWE-3665`)."""
    if manifest.get("authority_effect") != "None":
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Pilot manifest must declare authority_effect='None'."))

    pages = manifest.get("pages")
    if not isinstance(pages, list):
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Pilot manifest requires a 'pages' list."))

    seen_ids = [str(p.get("claim_id", "")).strip() for p in pages if isinstance(p, dict)]
    if tuple(seen_ids) != PILOT_CLAIM_IDS:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Pilot scope is fixed to {PILOT_CLAIM_IDS}; got {tuple(seen_ids)}.",
            )
        )

    attribution = manifest.get("attribution")
    if not isinstance(attribution, dict) or attribution.get("copied_algebrica_content") is not False:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                "Pilot manifest must record copied_algebrica_content=false and Algebrica design-inspiration credit.",
            )
        )

    for page in pages:
        cid = str(page.get("claim_id", ""))
        sources = page.get("sources")
        outputs = page.get("outputs")
        if not isinstance(sources, list) or not sources:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Pilot page {cid} has no bound sources."))
        if not isinstance(outputs, list) or not outputs:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Pilot page {cid} has no bound outputs."))
        source_ids = set()
        for src in sources:
            if not isinstance(src, dict) or not src.get("source_id") or not src.get("path"):
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Malformed source entry on {cid}."))
            sha = str(src.get("sha256", ""))
            if len(sha) != 64:
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Source {src.get('source_id')} missing 64-hex sha256."))
            source_ids.add(str(src["source_id"]))
        for out in outputs:
            if not isinstance(out, dict) or not out.get("output_id") or not out.get("kind"):
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Malformed output entry on {cid}."))
            deps = out.get("depends_on_sources")
            if not isinstance(deps, list) or not deps or any(d not in source_ids for d in deps):
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Output {out.get('output_id')} on {cid} has unresolved source dependencies.",
                    )
                )
        if cid == "DER-49" and (
            page.get("page_mode") != "discrepancy_audit"
            or page.get("correspondence_status") != "UNRESOLVED"
        ):
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "DER-49 must remain page_mode='discrepancy_audit' with correspondence_status='UNRESOLVED' while mismatch remains.",
                )
            )

    return Ok({"validated_pages": list(PILOT_CLAIM_IDS), "edition_revision": manifest.get("edition_revision", "")})


@dataclass(frozen=True)
class PilotStalenessReport:
    """T7-COR dependency-bound staleness evaluation across the three pilot pages."""

    edition_revision: str
    changed_sources: dict[str, tuple[str, str]]
    page_statuses: dict[str, str]
    output_statuses: dict[str, str]
    positive_label_blocked_pages: tuple[str, ...]
    requires_proof_replay_pages: tuple[str, ...]


def evaluate_pilot_staleness(
    manifest: Mapping[str, Any],
    current_digests: Mapping[str, str],
) -> Result[PilotStalenessReport, Refusal]:
    """Detect stale pilot outputs when bound source digests change (retaining old receipts).

    - Semantic/formal source changes mark all dependent outputs (paragraphs, examples,
      figures/captions, status panels, exports) `STALE_NEEDS_RE_REVIEW` and block
      positive verification labels even if prior receipts say PASS.
    - Text/credit-only source changes flag only their dependent outputs without
      triggering unrelated proof replay.
    - Unaffected pages remain `VALID`.
    """
    val = validate_pilot_source_manifest(manifest)
    if val.is_err:
        return Err(val.unwrap_err())

    changed_sources: dict[str, tuple[str, str]] = {}
    page_statuses: dict[str, str] = {}
    output_statuses: dict[str, str] = {}
    blocked_positive: list[str] = []
    replay_pages: list[str] = []

    for page in manifest["pages"]:
        cid = str(page["claim_id"])
        changed_ids: set[str] = set()
        semantic_changed = False
        formal_changed = False

        for src in page["sources"]:
            sid = str(src["source_id"])
            path = str(src["path"])
            pinned_sha = str(src["sha256"])
            live_sha = current_digests.get(path, pinned_sha)
            if live_sha != pinned_sha:
                changed_sources[path] = (pinned_sha, live_sha)
                changed_ids.add(sid)
                impact = str(src.get("change_impact", "semantic_scope"))
                if impact in ("semantic_scope", "formal_witness"):
                    semantic_changed = True
                if impact == "formal_witness":
                    formal_changed = True

        page_has_stale_output = False
        for out in page["outputs"]:
            oid = str(out["output_id"])
            deps = {str(d) for d in out["depends_on_sources"]}
            if deps & changed_ids:
                output_statuses[oid] = "STALE_NEEDS_RE_REVIEW"
                page_has_stale_output = True
            else:
                output_statuses[oid] = "VALID"

        if page_has_stale_output:
            page_statuses[cid] = "STALE_NEEDS_RE_REVIEW"
            if semantic_changed:
                blocked_positive.append(cid)
            if formal_changed:
                replay_pages.append(cid)
        else:
            page_statuses[cid] = "VALID"

    return Ok(
        PilotStalenessReport(
            edition_revision=str(manifest.get("edition_revision", "")),
            changed_sources=changed_sources,
            page_statuses=page_statuses,
            output_statuses=output_statuses,
            positive_label_blocked_pages=tuple(blocked_positive),
            requires_proof_replay_pages=tuple(replay_pages),
        )
    )


def _escape_html(text: str) -> str:
    return (
        text.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
        .replace("'", "&#x27;")
    )


def _classify_node_display_status(node: Mapping[str, Any]) -> str:
    claim_alignment = node.get("claim_alignment")
    if isinstance(claim_alignment, dict) and claim_alignment.get("status") in ("MISMATCH", "STALE"):
        return "mismatch"
    if isinstance(node.get("discrepancy_record"), dict) and node.get("discrepancy_record"):
        return "mismatch"
    tax = node.get("taxonomy_review")
    if isinstance(tax, dict) and "checks recorded fractions" in str(tax.get("rationale", "")).lower():
        return "mismatch"
    bucket = str(node.get("bucket", ""))
    status_detail = str(node.get("status_detail", ""))
    gate_status = str(node.get("gate_status", ""))
    if status_detail == "DISCHARGED_PROOF_OBLIGATION":
        return "closed"
    if bucket == "OWED":
        return "open"
    if bucket == "DERIVED" and (gate_status == "OWED" or "CONDITIONAL" in status_detail):
        return "conditional"
    if bucket == "DERIVED":
        return "result"
    return "other"


def _classify_rust_artifacts(artifacts: Sequence[Mapping[str, Any]]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Separate Rust implementation files from Rust check/test targets."""
    implementations: list[dict[str, Any]] = []
    checks: list[dict[str, Any]] = []
    for art in artifacts:
        if not isinstance(art, dict):
            continue
        kind = str(art.get("kind", ""))
        rel_file = str(art.get("file") or art.get("path") or "")
        role = str(art.get("role", ""))
        if kind == "rust_check":
            target = str(art.get("target", ""))
            if target.startswith(("test:", "bin:")) or "checks" in rel_file or "test" in rel_file:
                checks.append(dict(art))
            else:
                implementations.append(dict(art))
        elif rel_file.endswith(".rs"):
            if "checks" in rel_file or "/tests/" in rel_file or "check" in role:
                checks.append(dict(art))
            else:
                implementations.append(dict(art))
    return implementations, checks


def build_thin_heatmap_model(
    *,
    edition_revision: str,
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
    atlas_inventory: Atlas25CustodyReport,
    atlas_base_href: str = "../../atlas/",
    routes: Sequence[Mapping[str, Any]] = (),
    obligations: Sequence[Mapping[str, Any]] = (),
    transitions: Sequence[Mapping[str, Any]] = (),
    external_credits: Sequence[Mapping[str, Any]] = (),
) -> Result[dict[str, Any], Refusal]:
    """Build parameterized, edition-bound horizontal heat-map reader model (G0/G4)."""
    clean_href = atlas_base_href.strip()
    lower_href = clean_href.lower()
    if (
        not clean_href
        or any(ord(ch) < 32 for ch in clean_href)
        or lower_href.startswith(("javascript:", "data:", "vbscript:", "file:"))
        or "file://" in lower_href
        or ":/users/" in lower_href
        or ":\\users\\" in lower_href
    ):
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"atlas_base_href must be a safe parameterized/relative URL, not workstation-bound or script URI: {atlas_base_href!r}",
            )
        )
    if not clean_href.endswith("/"):
        clean_href = clean_href + "/"

    edge_status_counts: dict[str, int] = {}
    edges_by_node: dict[str, list[dict[str, Any]]] = {}
    for eid, edge in sorted(edges.items()):
        gs = str(edge.get("gate_status", "UNKNOWN"))
        edge_status_counts[gs] = edge_status_counts.get(gs, 0) + 1
        rec = {
            "edge_id": eid,
            "from_id": str(edge.get("from_id", "")),
            "to_id": str(edge.get("to_id", "")),
            "kind": str(edge.get("kind", "")),
            "is_deductive": bool(edge.get("is_deductive", False)),
            "relation_class": "deductive" if bool(edge.get("is_deductive", False)) else "reading_or_context",
            "gate_status": gs,
            "note": str(edge.get("note", "")),
        }
        edges_by_node.setdefault(rec["from_id"], []).append(rec)
        if rec["to_id"] != rec["from_id"]:
            edges_by_node.setdefault(rec["to_id"], []).append(rec)

    routes_by_target: dict[str, list[dict[str, Any]]] = {}
    for r in routes:
        tid = str(r.get("target_id", "")).strip()
        if tid:
            routes_by_target.setdefault(tid, []).append(dict(r))

    obligations_by_id: dict[str, list[dict[str, Any]]] = {}
    for ob in obligations:
        oid = str(ob.get("obligation_id", "")).strip()
        if oid:
            obligations_by_id.setdefault(oid, []).append(dict(ob))

    transitions_by_node: dict[str, list[dict[str, Any]]] = {}
    for tr in transitions:
        for key in ("from_presentation_id", "to_presentation_id", "claim_id"):
            ref = str(tr.get(key, "")).strip()
            if ref:
                transitions_by_node.setdefault(ref, []).append(dict(tr))

    credits_by_node: dict[str, list[dict[str, Any]]] = {}
    for cr in external_credits:
        nid = str(cr.get("node_id") or cr.get("result_id") or "").strip()
        if nid:
            credits_by_node.setdefault(nid, []).append(dict(cr))

    stage_buckets: dict[str, dict[str, int]] = {}
    node_records: list[dict[str, Any]] = []
    for nid in sorted(nodes.keys()):
        node = nodes[nid]
        layer = str(node.get("layer", "")).strip() or "UNPLACED"
        status_cls = _classify_node_display_status(node)
        stage_counts = stage_buckets.setdefault(layer, {"total": 0})
        stage_counts["total"] += 1
        stage_counts[status_cls] = stage_counts.get(status_cls, 0) + 1

        artifacts = [a for a in (node.get("artifacts") or []) if isinstance(a, dict)]
        lean_artifacts = [a for a in artifacts if a.get("kind") == "lean_decl"]
        prose_artifacts = [
            a for a in artifacts
            if a.get("kind") == "local_disk" and a.get("role") != "rust_implementation"
        ]
        rust_impls, rust_checks = _classify_rust_artifacts(artifacts)

        media_availability = {
            "prose": "present" if prose_artifacts else ("inline_statement_only" if node.get("statement") else "missing"),
            "math": "present" if node.get("statement") else "missing",
            "lean": "present" if lean_artifacts else "unindexed_or_inapplicable",
            "rust_implementation": "present" if rust_impls else "unindexed_or_inapplicable",
            "rust_checks": "present" if rust_checks else "unindexed_or_inapplicable",
        }
        node_credits = list(credits_by_node.get(nid, ()))
        if isinstance(node.get("external_attribution"), dict):
            node_credits.append(dict(node["external_attribution"]))

        node_edges = edges_by_node.get(nid, [])
        node_records.append(
            {
                "id": nid,
                "code": str(node.get("code", "")),
                "title": str(node.get("title", nid)),
                "statement": str(node.get("statement", "")),
                "statement_sha256": str(node.get("statement_sha256", "")),
                "layer": layer,
                "bucket": str(node.get("bucket", "")),
                "status_detail": str(node.get("status_detail", "")),
                "gate_status": str(node.get("gate_status", "")),
                "display_status": status_cls,
                "holds_on": list(node.get("holds_on") or []),
                "defines_terms": list(node.get("defines_terms") or []),
                "claim_alignment": node.get("claim_alignment"),
                "discrepancy_record": node.get("discrepancy_record"),
                "taxonomy_review": node.get("taxonomy_review"),
                "media_availability": media_availability,
                "media": {
                    "prose": prose_artifacts,
                    "lean": lean_artifacts,
                    "rust_implementation": rust_impls,
                    "rust_checks": rust_checks,
                },
                "receipt_paths": sorted({
                    artifact["receipt_path"] for artifact in artifacts
                    if isinstance(artifact.get("receipt_path"), str) and artifact["receipt_path"]
                }),
                "connections": node_edges,
                "reviewed_routes": routes_by_target.get(nid, []),
                "obligation_outcomes": obligations_by_id.get(nid, []),
                "presentation_transitions": transitions_by_node.get(nid, []),
                "external_credits": node_credits,
            }
        )

    stages = [
        {"stage": st, "counts": stage_buckets[st]}
        for st in sorted(stage_buckets.keys(), key=lambda s: (s == "UNPLACED", s))
    ]
    atlas_links = [
        {
            "filename": rec.filename,
            "href": f"{clean_href}{rec.filename}",
            "format_kind": rec.format_kind,
            "byte_size": rec.byte_size,
            "sha256": rec.sha256,
            "capability_note": rec.capability_note,
        }
        for rec in atlas_inventory.files
    ]
    return Ok(
        {
            "schema_version": "omega_codex.dag_v2_thin_reader/1",
            "authority_effect": "None",
            "edition_revision": edition_revision,
            "atlas_base_href": clean_href,
            "node_count": len(node_records),
            "edge_count": len(edges),
            "edge_gate_status_counts": dict(sorted(edge_status_counts.items())),
            "stages": stages,
            "nodes": node_records,
            "atlas_files": atlas_links,
            "tabs": ["Prose", "Math", "Lean", "Rust", "Connections", "Receipts"],
        }
    )


def _featured_derivation_links(model: Mapping[str, Any]) -> str:
    """HTML anchors for each pilot reading and its Markdown, JSON and BibTeX exports."""
    pages = model.get("pilot_pages") or []
    if not isinstance(pages, list):
        return ""
    items: list[str] = []
    labels = (
        ("href", "Read {claim}"),
        ("markdown_href", "{claim} Markdown"),
        ("json_href", "{claim} JSON"),
        ("bibtex_href", "{claim} BibTeX"),
    )
    for pilot in pages:
        if not isinstance(pilot, Mapping):
            continue
        claim = str(pilot.get("id") or "")
        for key, template in labels:
            href = pilot.get(key)
            if not isinstance(href, str) or not href:
                continue
            if any(ord(ch) < 32 for ch in href) or "\\" in href or href.startswith("//") or ":" in href:
                continue
            items.append(f'<a href="{_escape_html(href)}">{_escape_html(template.format(claim=claim))}</a>')
    return "".join(items)


def render_thin_heatmap_html(model: Mapping[str, Any]) -> str:
    """Render standalone, accessible, XSS-safe DOM-only horizontal heat-map reader HTML."""
    edition = _escape_html(str(model.get("edition_revision", "")))
    atlas_base = _escape_html(str(model.get("atlas_base_href", "../../atlas/")))
    payload_json = (
        json.dumps(model, ensure_ascii=False, separators=(",", ":"))
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("&", "\\u0026")
    )
    featured = _featured_derivation_links(model)
    featured_hidden = "" if featured else " hidden"
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<title>Omega Codex · DAG v2 Reader ({edition})</title>
<style>
:root{{--ink:#182c2d;--muted:#506561;--line:#cbd6cd;--paper:#f7f8f1;--white:#fffef9;--accent:#145e59;--result:#357e68;--conditional:#a77627;--open:#d9b651;--mismatch:#b34738;--closed:#779baf;--other:#a0a8a4}}
*{{box-sizing:border-box}}body{{margin:0;color:var(--ink);background:var(--paper);font:15px/1.5 "Segoe UI",Arial,sans-serif;overflow-wrap:anywhere}}
main{{max-width:1320px;margin:auto;padding:24px clamp(14px,3vw,48px)}}
header{{display:flex;justify-content:space-between;align-items:center;gap:12px;border-bottom:1px solid var(--line);padding-bottom:12px}}
.mono{{font:13px/1.4 Consolas,monospace;overflow-wrap:anywhere;word-break:break-word}}h1{{font:600 clamp(1.7rem,4vw,2.6rem)/1.15 Georgia,serif;margin:0}}#stages{{display:grid;grid-auto-flow:column;grid-auto-columns:minmax(130px,1fr);overflow-x:auto;gap:6px;margin:16px 0;padding:3px}}
#pilot-links{{display:flex;flex-wrap:wrap;gap:6px 14px;margin-top:12px}}
#page-controls{{display:flex;align-items:center;flex-wrap:wrap;gap:10px;margin-top:14px}}
[hidden]{{display:none!important}}\n#page-controls button,.tab-link{{padding:4px 8px}}
#detail-meta{{color:var(--muted)}}
.stage{{min-width:0;background:var(--white);border:1px solid var(--line);border-radius:6px;padding:8px;text-align:left;cursor:pointer;overflow-wrap:anywhere;word-break:break-word}}
.stage strong{{display:block;overflow-wrap:anywhere;word-break:break-word}}
.stage[aria-pressed=true]{{border-color:var(--accent);background:#e7eee6}}
.bar{{display:flex;height:14px;gap:1px;margin-top:6px;overflow:hidden;border-radius:3px}}.bar i{{min-width:2px;height:100%;display:block}}
.legend{{display:flex;flex-wrap:wrap;gap:12px;font-size:13px;color:var(--muted);margin:8px 0 14px}}
.legend-item{{display:inline-flex;align-items:center;gap:5px}}.swatch{{width:12px;height:12px;border-radius:2px;display:inline-block}}
.result{{background:var(--result)}}.conditional{{background:var(--conditional)}}.open{{background:var(--open)}}.mismatch{{background:var(--mismatch)}}.closed{{background:var(--closed)}}.other{{background:var(--other)}}
.tabs{{display:flex;flex-wrap:wrap;gap:6px;border-bottom:1px solid var(--line);margin:14px 0}}
.tabs button{{border:0;border-bottom:3px solid transparent;background:none;padding:6px 10px;cursor:pointer}}
.tabs button[aria-selected=true]{{border-color:var(--accent);font-weight:600}}
.panel{{background:var(--white);border:1px solid var(--line);border-radius:6px;padding:16px;margin-top:16px;min-width:0}}
.row{{display:grid;grid-template-columns:minmax(0,130px) minmax(0,1fr);gap:8px;padding:6px 4px;border-top:1px solid #e1e5df;text-decoration:none;color:inherit}}
.row>*{{min-width:0;overflow-wrap:anywhere;word-break:break-word}}
#search{{max-width:100%}}
.row:focus,.stage:focus,.tabs button:focus{{outline:2px solid var(--accent);outline-offset:2px}}
pre{{white-space:pre-wrap;word-break:break-word;margin:0;font:13px/1.45 Consolas,monospace}}
footer{{margin-top:24px;padding-top:12px;border-top:1px solid var(--line);font-size:13px;color:var(--muted)}}
@media(max-width:720px){{.row{{grid-template-columns:1fr}}header{{flex-direction:column;align-items:flex-start}}}}
{READING_TABS_CSS}
</style>
</head>
<body>
<main>
<header>
  <h1>Omega Codex Derivation Atlas</h1>
  <span class="mono" id="edition-badge">Edition: {edition}</span>
</header>
<div style="margin:14px 0;display:flex;gap:12px;flex-wrap:wrap;align-items:center">
  <label for="search">Find a derivation</label>
  <input id="search" type="search" placeholder="ID, title or layer" style="padding:6px 10px;width:260px">
  <span id="edge-summary" class="mono"></span>
</div>
<nav id="pilot-links" aria-label="Featured derivations"{featured_hidden}>{featured}</nav>
<nav id="stages" aria-label="Reading stages and unplaced nodes"></nav>
<div id="legend" class="legend" aria-label="Status legend"></div>
<section id="list-panel" class="panel" aria-label="Filtered nodes"><h2 id="list-title">Nodes</h2><div id="rows"></div>
  <div id="page-controls" hidden>
    <button type="button" id="prev-page">Previous page</button>
    <span id="page-number" aria-live="polite"></span>
    <button type="button" id="next-page">Next page</button>
  </div>
</section>
<section id="detail-panel" class="panel" hidden aria-label="Selected node detail">
  <div style="display:flex;justify-content:space-between;align-items:center">
    <strong id="detail-id" class="mono"></strong>
    <button id="back-btn" type="button">Back to map (Esc)</button>
  </div>
  <h2 id="detail-title" tabindex="-1"></h2>
  <p id="detail-meta" class="mono"></p>
  <div id="tabs" class="tabs" role="tablist" aria-label="Node media tabs"></div>
  <div id="tab-pane" role="tabpanel"></div>
</section>
<footer>
  <div><a href="{atlas_base}reconstruction_map.html">Original interactive atlas</a> · Preserves all 25 immediate atlas originals.</div>
  <details><summary>Original atlas files (25)</summary><ul id="atlas-files"></ul></details>
</footer>
</main>
<script id="dag-v2-reader-data" type="application/json">{payload_json}</script>
<script>
(function(){{
  const DATA = JSON.parse(document.getElementById("dag-v2-reader-data").textContent);
  const byId = Object.fromEntries(DATA.nodes.map(n => [n.id, n]));
  const STATUS_KEYS = [
    ["result", "Derived result"],
    ["conditional", "Conditional"],
    ["open", "Open obligation"],
    ["mismatch", "Scope mismatch / review needed"],
    ["closed", "Discharged"],
    ["other", "Other"]
  ];
  let selectedStage = null, activeTab = "Prose", pinnedReturnId = null;
  let page = 0;
  const pageSize = 100;
  const stageLabel = stage => stage.toLowerCase().replaceAll("_", " ");
  const edgeParts = Object.entries(DATA.edge_gate_status_counts).map(([k,v]) => k + ": " + v);
  document.getElementById("edge-summary").textContent = "Edges (" + DATA.edge_count + "): " + (edgeParts.join(", ") || "none");

  const legendEl = document.getElementById("legend");
  STATUS_KEYS.forEach(([cls, label]) => {{
    const item = document.createElement("span");
    item.className = "legend-item";
    const sw = document.createElement("span");
    sw.className = "swatch " + cls;
    const txt = document.createElement("span");
    txt.textContent = label;
    item.appendChild(sw);
    item.appendChild(txt);
    legendEl.appendChild(item);
  }});

  const stagesEl = document.getElementById("stages");
  function renderStages(){{
    stagesEl.replaceChildren();
    DATA.stages.forEach(s => {{
      const btn = document.createElement("button");
      btn.className = "stage";
      btn.type = "button";
      btn.setAttribute("aria-pressed", String(selectedStage === s.stage));
      const titleEl = document.createElement("strong");
      titleEl.textContent = stageLabel(s.stage);
      btn.title = s.stage;
      const countEl = document.createElement("div");
      countEl.className = "mono";
      countEl.textContent = String(s.counts.total);
      const barEl = document.createElement("div");
      barEl.className = "bar";
      STATUS_KEYS.forEach(([cls]) => {{
        const c = s.counts[cls] || 0;
        if(c > 0){{
          const seg = document.createElement("i");
          seg.className = cls;
          seg.style.flexGrow = String(c);
          barEl.appendChild(seg);
        }}
      }});
      btn.appendChild(titleEl);
      btn.appendChild(countEl);
      btn.appendChild(barEl);
      btn.onclick = () => {{ selectedStage = selectedStage === s.stage ? null : s.stage; page = 0; renderStages(); renderList(); stagesEl.children[DATA.stages.indexOf(s)].focus(); }};
      stagesEl.appendChild(btn);
    }});
  }}

  const atlasList = document.getElementById("atlas-files");
  DATA.atlas_files.forEach(f => {{
    const li = document.createElement("li");
    const a = document.createElement("a");
    a.setAttribute("href", f.href);
    a.textContent = f.filename;
    li.appendChild(a);
    li.appendChild(document.createTextNode(" (" + f.format_kind + ", " + f.byte_size + " B) — " + f.capability_note));
    atlasList.appendChild(li);
  }});

  function filteredNodes(){{
    const q = document.getElementById("search").value.trim().toLowerCase();
    return DATA.nodes.filter(n => (!selectedStage || n.layer === selectedStage) && (!q || n.id.toLowerCase().includes(q) || n.title.toLowerCase().includes(q) || n.layer.toLowerCase().includes(q)));
  }}

  function renderList(){{
    const filtered = filteredNodes();
    document.getElementById("list-title").textContent = (selectedStage ? stageLabel(selectedStage) : "All stages") + " (" + filtered.length + " / " + DATA.node_count + ")";
    const rows = document.getElementById("rows");
    rows.replaceChildren();
    const totalPages = Math.max(1, Math.ceil(filtered.length / pageSize));
    page = Math.min(page, totalPages - 1);
    const offset = page * pageSize;
    const visible = filtered.slice(offset, offset + pageSize);
    document.getElementById("page-controls").hidden = totalPages === 1;
    document.getElementById("page-number").textContent = "Page " + (page + 1) + " of " + totalPages;
    document.getElementById("prev-page").disabled = page === 0;
    document.getElementById("next-page").disabled = page + 1 === totalPages;
    visible.forEach(n => {{
      const a = document.createElement("a");
      a.className = "row";
      a.setAttribute("href", "#" + encodeURIComponent(n.id));
      a.setAttribute("data-node-id", n.id);
      const idSpan = document.createElement("span");
      idSpan.className = "mono";
      idSpan.textContent = n.id;
      const titleSpan = document.createElement("span");
      titleSpan.textContent = n.title + " [" + n.display_status + "]";
      a.appendChild(idSpan);
      a.appendChild(titleSpan);
      rows.appendChild(a);
    }});
  }}

{READING_TABS_JS}
  function renderTab(node){{
    const pane = document.getElementById("tab-pane");
    pane.replaceChildren();
    const activeButton = document.querySelector('#tabs [aria-selected="true"]');
    pane.setAttribute("aria-labelledby", activeButton.id);
    const pre = document.createElement("pre");
    function showSources(title, records, container = pane) {{
      if (!records.length) return;
      const heading = document.createElement("h3");
      heading.textContent = title;
      container.appendChild(heading);
      const list = document.createElement("ul");
      for (const record of records) {{
        const path = record.file || record.path;
        if (typeof path !== "string" || !path) continue;
        const parts = path.split("/");
        if (parts.some(part => part === "" || part === "." || part === "..")) continue;
        const item = document.createElement("li");
        const label = record.label || path + (record.target ? " · " + record.target : "");
        if (DATA.source_base_href) {{
          const a = document.createElement("a");
          const base = /^[0-9a-f]{{40}}$/.test(record.revision || "")
            ? DATA.source_base_href.replace(DATA.edition_revision + "/", record.revision + "/")
            : DATA.source_base_href;
          const lines = Number.isInteger(record.start_line) && Number.isInteger(record.end_line)
            ? "#L" + record.start_line + "-L" + record.end_line : "";
          a.href = base + parts.map(part => encodeURIComponent(part)).join("/") + lines;
          a.textContent = label;
          item.appendChild(a);
        }} else {{
          item.textContent = label;
        }}
        list.appendChild(item);
      }}
      if (list.children.length) container.appendChild(list);
    }}
    if (activeTab === "Prose" || activeTab === "Math") {{
      renderReadingTab(pane, node, activeTab, showSources);
      return;
    }}
    if(activeTab === "Lean"){{
      pre.textContent = "Status: " + node.media_availability.lean + "\\n" + JSON.stringify(node.media.lean, null, 2);
    }} else if(activeTab === "Rust"){{
      pre.textContent = "Rust Implementation (" + node.media_availability.rust_implementation + "):\\n"
        + JSON.stringify(node.media.rust_implementation, null, 2)
        + "\\n\\nRust Checks (" + node.media_availability.rust_checks + "):\\n"
        + JSON.stringify(node.media.rust_checks, null, 2);
    }} else if(activeTab === "Connections"){{
      const connections = readingText("div", "", "reading");
      connections.appendChild(readingText("p", "Follow a connected node to read its claim. Arrows and relation labels follow the recorded graph."));
      for (const [heading, incoming] of [["Incoming connections", true], ["Outgoing connections", false]]) {{
        connections.appendChild(readingText("h3", heading));
        const edges = (node.connections || []).filter(edge => incoming ? edge.to_id === node.id : edge.from_id === node.id);
        if (!edges.length) {{
          connections.appendChild(readingText("p", "No recorded " + heading.toLowerCase() + "."));
          continue;
        }}
        const list = document.createElement("ul");
        for (const edge of edges) {{
          const peerId = incoming ? edge.from_id : edge.to_id;
          const peer = byId[peerId];
          const item = document.createElement("li");
          const label = peerId + (peer ? " · " + peer.title : " · absent from this edition");
          const link = readingText(peer ? "a" : "span", label);
          if (peer) {{
            link.href = "#" + encodeURIComponent(peerId);
            link.setAttribute("data-peer-id", peerId);
          }}
          item.appendChild(link);
          item.appendChild(readingText("p", edge.from_id + " → " + edge.to_id + " · " + edge.kind
            + " · " + (edge.is_deductive ? "deductive" : "reading or context") + " · gate=" + edge.gate_status));
          if (edge.note) item.appendChild(readingText("p", edge.note));
          list.appendChild(item);
        }}
        connections.appendChild(list);
      }}
      const raw = readingDisclosure("Raw connection records");
      pre.textContent = JSON.stringify({{edges: node.connections || [], presentation_transitions: node.presentation_transitions || []}}, null, 2);
      raw.appendChild(pre);
      connections.appendChild(raw);
      pane.appendChild(connections);
      return;
    }} else {{
      pre.textContent = JSON.stringify({{
        edition: DATA.edition_revision,
        gate_status: node.gate_status,
        claim_alignment: node.claim_alignment,
        discrepancy_record: node.discrepancy_record,
        taxonomy_review: node.taxonomy_review,
        obligation_outcomes: node.obligation_outcomes || [],
        reviewed_routes: node.reviewed_routes || [],
        external_credits: node.external_credits || []
      }}, null, 2);
    }}
    pane.appendChild(pre);
    if (activeTab === "Lean") {{
      showSources("Lean source", node.media.lean);
    }} else if (activeTab === "Rust") {{
      showSources("Implementation", node.media.rust_implementation);
      showSources("Checks", node.media.rust_checks);
    }} else if (activeTab === "Receipts") {{
      showSources("Registered receipts", (node.receipt_paths || []).map(path => ({{path}})));
    }}
  }}

  function selectTab(node, tabName, moveFocus){{
    activeTab = tabName;
    const buttons = Array.from(document.querySelectorAll('#tabs button[role="tab"]'));
    buttons.forEach(btn => {{
      const selected = btn.getAttribute("data-tab") === activeTab;
      btn.setAttribute("aria-selected", String(selected));
      btn.tabIndex = selected ? 0 : -1;
      if(selected && moveFocus) btn.focus();
    }});
    renderTab(node);
  }}

  function openNode(id){{
    const node = byId[id]; if(!node) return;
    if (!document.getElementById("list-panel").hidden) pinnedReturnId = id;
    document.getElementById("list-panel").hidden = true;
    document.getElementById("detail-panel").hidden = false;
    document.getElementById("detail-id").textContent = node.id;
    document.getElementById("detail-title").textContent = node.title;
    document.getElementById("detail-meta").textContent = node.layer + " · " + node.bucket + " · " + node.status_detail + " · gate=" + node.gate_status;
    const tabsEl = document.getElementById("tabs");
    tabsEl.replaceChildren();
    DATA.tabs.forEach((t, idx) => {{
      const b = document.createElement("button");
      b.type = "button";
      b.setAttribute("role", "tab");
      b.setAttribute("data-tab", t);
      b.setAttribute("aria-controls", "tab-pane");
      b.id = "media-tab-" + idx;
      b.textContent = t;
      const isSelected = t === activeTab;
      b.setAttribute("aria-selected", String(isSelected));
      b.tabIndex = isSelected ? 0 : -1;
      b.onclick = () => selectTab(node, t, true);
      b.onkeydown = e => {{
        if(e.key === "ArrowRight"){{ e.preventDefault(); selectTab(node, DATA.tabs[(idx + 1) % DATA.tabs.length], true); }}
        else if(e.key === "ArrowLeft"){{ e.preventDefault(); selectTab(node, DATA.tabs[(idx - 1 + DATA.tabs.length) % DATA.tabs.length], true); }}
        else if(e.key === "Home"){{ e.preventDefault(); selectTab(node, DATA.tabs[0], true); }}
        else if(e.key === "End"){{ e.preventDefault(); selectTab(node, DATA.tabs[DATA.tabs.length - 1], true); }}
      }};
      tabsEl.appendChild(b);
    }});
    renderTab(node);
    document.getElementById("detail-title").focus();
  }}

  function closeNode(){{
    document.getElementById("detail-panel").hidden = true;
    document.getElementById("list-panel").hidden = false;
    if(location.hash) history.replaceState(null, "", location.pathname + location.search);
    const returnId = pinnedReturnId;
    pinnedReturnId = null;
    if(returnId){{
      let prev = document.querySelector('#rows a[data-node-id="' + CSS.escape(returnId) + '"]');
      if (!prev) {{
        const index = filteredNodes().findIndex(node => node.id === returnId);
        if (index >= 0) {{
          page = Math.floor(index / pageSize);
          renderList();
          prev = document.querySelector('#rows a[data-node-id="' + CSS.escape(returnId) + '"]');
        }}
      }}
      if(prev){{ prev.focus(); return; }}
    }}
    document.getElementById("search").focus();
  }}

  document.getElementById("back-btn").onclick = closeNode;
  document.getElementById("search").oninput = () => {{ page = 0; renderList(); }};
  document.getElementById("prev-page").onclick = () => {{ if (page > 0) page--; renderList(); }};
  document.getElementById("next-page").onclick = () => {{ page++; renderList(); }};
  window.addEventListener("keydown", e => {{ if(e.key === "Escape" && !document.getElementById("detail-panel").hidden) closeNode(); }});
  function followHash() {{
    let id;
    try {{ id = decodeURIComponent(location.hash.slice(1)); }}
    catch {{ return; }}
    if (id && Object.hasOwn(byId, id)) {{ activeTab = "Prose"; openNode(id); }}
    else if (!document.getElementById("detail-panel").hidden) closeNode();
  }}
  window.addEventListener("hashchange", followHash);
  renderStages();
  renderList();
  followHash();
}})();
</script>
</body>
</html>
"""


__all__ = [
    "ATLAS_25_MANIFEST",
    "ATLAS_HOMES",
    "ATLAS_MAINTENANCE_FILES",
    "select_atlas_files",
    "EXPECTED_FORMAT_COUNTS",
    "PILOT_CLAIM_IDS",
    "Atlas25CustodyReport",
    "AtlasFileRecord",
    "PilotStalenessReport",
    "build_thin_heatmap_model",
    "evaluate_pilot_staleness",
    "render_thin_heatmap_html",
    "validate_pilot_source_manifest",
    "verify_atlas_25_inventory",
]
