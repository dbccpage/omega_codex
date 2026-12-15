"""Local static preview exporter implementing read-model bundle export for local dev & browser tests."""

from __future__ import annotations

import json
from pathlib import Path

from ..domain.entities import SnapshotBundle
from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.ports import GitSourcePort
from ..domain.result import Err, Ok, Result


def _write_json(path: Path, payload: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(payload, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )


def export_local_preview_bundle(
    bundle: SnapshotBundle,
    git_source: GitSourcePort,
    out_dir: Path,
    max_preview_blobs: int = 250,
) -> Result[dict[str, int], ReaderIngestError]:
    """Export partitioned JSON read models + wall assets + sampled cited blobs for local Vite preview."""
    try:
        out_dir.mkdir(parents=True, exist_ok=True)

        summary = {
            "git_revision": bundle.revision.sha,
            "claim_map_revision": bundle.claim_map_revision,
            "preferred_path_rule": bundle.preferred_path_rule,
            "node_count": len(bundle.claims),
            "edge_count": len(bundle.edges),
            "evidence_count": len(bundle.evidence),
            "file_count": len(bundle.files),
            "open_obligation_count": len(bundle.open_obligations),
            "reading_step_count": len(bundle.reading_steps),
            "rung_micro_step_count": len(bundle.rung_micro_steps),
            "claim_map_link_count": len(bundle.claim_map_links),
            "atlas_section_count": len(bundle.atlas_sections),
            "changelog_count": len(bundle.changelog_entries),
            "provenance_count": len(bundle.provenance_entries),
            "tfqm_count": len(bundle.tfqm_records),
            "wall_asset_count": len(bundle.wall_assets),
            "blob_uploaded_count": sum(1 for b in bundle.blobs if not b.body_omitted),
            "blob_omitted_count": sum(1 for b in bundle.blobs if b.body_omitted),
            "generated_at": "2026-11-22T00:00:00Z",
        }
        _write_json(out_dir / "manifest.json", summary)

        _write_json(
            out_dir / "terms.json",
            [
                {"term_name": t.term_name, "supplier_claim_id": t.supplier_claim_id}
                for t in bundle.terms
            ],
        )

        _write_json(
            out_dir / "claims.json",
            [
                {
                    "id": c.id,
                    "code": c.code,
                    "title": c.title,
                    "statement": c.statement,
                    "bucket": c.bucket,
                    "status_detail": c.status_detail,
                    "status_category": c.status_category.value,
                    "is_open_obligation": c.is_open_obligation,
                    "layer": c.layer,
                    "place": c.place,
                    "holds_on": list(c.holds_on),
                    "defines_terms": list(c.defines_terms),
                    "statement_sha256": c.statement_sha256,
                }
                for c in bundle.claims
            ],
        )

        _write_json(
            out_dir / "edges.json",
            [
                {
                    "ordinal": e.ordinal,
                    "from_id": e.from_id,
                    "to_id": e.to_id,
                    "kind": e.kind,
                    "is_deductive": e.is_deductive,
                    "note": e.note,
                }
                for e in bundle.edges
            ],
        )

        _write_json(
            out_dir / "evidence.json",
            [
                {
                    "ordinal": ev.ordinal,
                    "claim_id": ev.claim_id,
                    "role": ev.role,
                    "raw_ref": ev.raw_ref,
                    "resolved_path": ev.resolved_path,
                    "fragment": ev.fragment,
                    "symbol": ev.symbol,
                    "annotation": ev.annotation,
                    "path_exists": ev.path_exists,
                }
                for ev in bundle.evidence
            ],
        )

        _write_json(
            out_dir / "rungs.json",
            [
                {
                    "rung_key": r.rung_key,
                    "rung_order": r.rung_order,
                    "name": r.name,
                    "about": r.about,
                    "exit_test": r.exit_test,
                    "status": r.status,
                    "forced_summary": r.forced_summary,
                    "admitted_summary": r.admitted_summary,
                    "missing_summary": r.missing_summary,
                }
                for r in bundle.rungs
            ],
        )

        _write_json(
            out_dir / "reading_steps.json",
            [
                {
                    "rung": s.rung,
                    "step_in_rung": s.step_in_rung,
                    "dag_id": s.dag_id,
                    "caption": s.caption,
                    "price_or_result_on_terms": s.price_or_result_on_terms,
                    "rung_section": s.rung_section,
                    "open_obligations_in_closure": list(s.open_obligations_in_closure),
                    "input_closure_dag_ids": list(s.input_closure_dag_ids),
                    "priced_intermediate_steps": list(s.priced_intermediate_steps),
                    "direct_terms_and_suppliers": [
                        list(p) for p in s.direct_terms_and_suppliers
                    ],
                    "inherited_terms_and_suppliers": [
                        list(p) for p in s.inherited_terms_and_suppliers
                    ],
                    "ledger_gap": s.ledger_gap,
                    "remaining_obligation": s.remaining_obligation,
                }
                for s in bundle.reading_steps
            ],
        )

        _write_json(
            out_dir / "rung_micro_steps.json",
            [
                {
                    "rung": m.rung,
                    "row_ordinal": m.row_ordinal,
                    "section": m.section,
                    "dag_id": m.dag_id,
                    "step_in_record": m.step_in_record,
                    "step_label": m.step_label,
                    "price": m.price,
                    "direct_terms": m.direct_terms,
                    "dag_status": m.dag_status,
                }
                for m in bundle.rung_micro_steps
            ],
        )

        _write_json(
            out_dir / "open_obligations.json",
            [
                {
                    "dag_id": o.dag_id,
                    "place": o.place,
                    "place_group": o.place_group.value,
                    "dag_status": o.dag_status,
                    "status_category": o.status_category.value,
                    "title": o.title,
                    "statement": o.statement,
                    "source_documents": list(o.source_documents),
                    "local_followup": o.local_followup,
                }
                for o in bundle.open_obligations
            ],
        )

        _write_json(
            out_dir / "files.json",
            [
                {
                    "path": f.path,
                    "git_mode": f.git_mode,
                    "git_blob": f.git_blob,
                    "bytes": f.bytes,
                    "topic": f.topic,
                    "kind": f.kind,
                    "preferred_path": f.preferred_path,
                    "same_blob_paths": f.same_blob_paths,
                    "owner_ids": list(f.owner_ids),
                    "previous_paths": list(f.previous_paths),
                }
                for f in bundle.files
            ],
        )

        _write_json(
            out_dir / "claim_map_links.json",
            [
                {
                    "dag_id": link.dag_id,
                    "ledger_claim_id": link.ledger_claim_id,
                    "link_strength": link.link_strength,
                    "ledger_status": link.ledger_status,
                    "ledger_lines": link.ledger_lines,
                    "has_atlas_prose": link.has_atlas_prose,
                    "atlas_prose_lines": list(link.atlas_prose_lines),
                }
                for link in bundle.claim_map_links
            ],
        )

        _write_json(
            out_dir / "atlas_passages.json",
            {
                str(p.source_line): {"heading": p.heading, "body": p.body}
                for p in bundle.atlas_passages
            },
        )

        _write_json(
            out_dir / "atlas_sections.json",
            [
                {
                    "ordinal": s.ordinal,
                    "level": s.level,
                    "anchor": s.anchor,
                    "heading": s.heading,
                    "line_start": s.line_start,
                    "line_end": s.line_end,
                    "body": s.body[:12000],
                    "body_truncated": len(s.body) > 12000,
                    "referenced_ids": list(s.referenced_ids),
                }
                for s in bundle.atlas_sections
            ],
        )

        _write_json(
            out_dir / "changelog.json",
            [
                {
                    "ordinal": ch.ordinal,
                    "heading": ch.heading,
                    "line_start": ch.line_start,
                    "body": ch.body,
                    "referenced_ids": list(ch.referenced_ids),
                }
                for ch in bundle.changelog_entries
            ],
        )

        _write_json(
            out_dir / "provenance.json",
            [
                {
                    "ordinal": pr.ordinal,
                    "current_path": pr.current_path,
                    "source_path": pr.source_path,
                    "sha256": pr.sha256,
                    "size_bytes": pr.size_bytes,
                    "edited_after_copy": pr.edited_after_copy,
                    "category": pr.category,
                }
                for pr in bundle.provenance_entries
            ],
        )

        _write_json(
            out_dir / "tfqm.json",
            {
                "migration_markdown": bundle.tfqm_migration_markdown,
                "atlas_readme_markdown": bundle.atlas_readme_markdown,
                "records": [
                    {
                        "ordinal": tr.ordinal,
                        "source_revision": tr.source_revision,
                        "record_type": tr.record_type,
                        "record_id": tr.record_id,
                        "stage": tr.stage,
                        "status": tr.status,
                        "joint_inputs": list(tr.joint_inputs),
                        "output_id": tr.output_id,
                        "summary": tr.summary,
                    }
                    for tr in bundle.tfqm_records
                ],
            },
        )

        # Copy committed wall SVG/PDF assets so /wall renders real posters locally
        walls_dir = out_dir / "walls"
        walls_dir.mkdir(parents=True, exist_ok=True)
        wall_manifest = []
        for asset in bundle.wall_assets:
            file_res = git_source.read_file(bundle.revision, asset.source_path)
            if file_res.is_ok():
                fname = Path(asset.source_path).name
                (walls_dir / fname).write_bytes(file_res.value)
                wall_manifest.append(
                    {
                        "asset_key": asset.asset_key,
                        "title": asset.title,
                        "rung": asset.rung,
                        "media_type": asset.media_type,
                        "byte_size": asset.byte_size,
                        "url": f"/preview/walls/{fname}",
                    }
                )
        _write_json(out_dir / "walls.json", wall_manifest)

        # Export blob catalog + priority cited source files (including OWE-05, DER-52, R1, oversized)
        blob_index: dict[str, dict[str, object]] = {}
        blobs_dir = out_dir / "blobs"
        blobs_dir.mkdir(parents=True, exist_ok=True)

        priority_paths = set()
        for ev in bundle.evidence:
            if ev.claim_id in {"OWE-05", "DER-52", "OWE-203", "DER-01", "DER-800", "DER-500"} and ev.resolved_path:
                priority_paths.add(ev.resolved_path)

        exported_blobs = 0
        for b in bundle.blobs:
            is_priority = b.sample_path in priority_paths
            body_exported = False
            if not b.body_omitted and (is_priority or exported_blobs < max_preview_blobs):
                raw_res = git_source.read_blob(b.git_blob)
                if raw_res.is_ok():
                    (blobs_dir / f"{b.git_blob}.txt").write_bytes(raw_res.value)
                    exported_blobs += 1
                    body_exported = True
            blob_index[b.sample_path] = {
                "git_blob": b.git_blob,
                "byte_size": b.byte_size,
                "content_type": b.content_type,
                "body_omitted": b.body_omitted,
                "head_excerpt": b.head_excerpt,
                "head_excerpt_lines": b.head_excerpt_lines,
                "preview_url": f"/preview/blobs/{b.git_blob}.txt" if body_exported else None,
            }

        # Map all cited paths pointing to the same blob
        by_oid = {v["git_blob"]: v for v in blob_index.values()}
        for f in bundle.files:
            if f.git_blob in by_oid and f.path not in blob_index:
                blob_index[f.path] = by_oid[f.git_blob]

        _write_json(out_dir / "blobs_index.json", blob_index)
        return Ok({"exported_blobs": exported_blobs, "wall_assets": len(wall_manifest)})
    except OSError as exc:
        return Err(
            ReaderIngestError(
                code=ErrorCode.PERSISTENCE_FAILURE,
                message=f"Failed writing preview bundle to {out_dir}: {exc}",
            )
        )
