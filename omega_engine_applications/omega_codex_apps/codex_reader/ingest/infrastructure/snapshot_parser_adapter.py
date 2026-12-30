"""Concrete SnapshotParserPort orchestrating ACL parsing across DAG, spine, and all 24 atlas/ files."""

from __future__ import annotations

from ..domain.entities import BlobRecord, RungMicroStepRecord, SnapshotBundle
from ..domain.errors import ReaderIngestError
from ..domain.ports import GitSourcePort, GitTreeEntry
from ..domain.result import Err, Ok, Result
from ..domain.value_objects import (
    MAX_INLINE_BLOB_BYTES,
    GitRevision,
    build_bounded_excerpt,
    content_type_for_path,
)
from .dag_acl_parser import (
    build_open_obligations,
    build_tracked_dag_files,
    collect_wall_assets,
    parse_atlas_markdown_sections,
    parse_changelog_markdown,
    parse_claim_map_yaml,
    parse_dag,
    parse_provenance_json,
    parse_reading_steps_tsv,
    parse_rung_micro_steps,
    parse_spine,
    parse_tfqm_tsv,
    atlas_home,
    rung_micro_tsv_catalog,
)
from .dag_v2_acl_parser import parse_dag_v2_bundle


def _read_optional(
    git_source: GitSourcePort,
    revision: GitRevision,
    all_entries: dict[str, GitTreeEntry],
    path: str,
) -> bytes | None:
    if path not in all_entries:
        return None
    res = git_source.read_file(revision, path)
    return res.value if res.is_ok() else None


class GitAtlasSnapshotParser:
    """Reads a single committed Git revision and produces a complete SnapshotBundle."""

    def build_bundle(
        self,
        revision: GitRevision,
        git_source: GitSourcePort,
    ) -> Result[SnapshotBundle, ReaderIngestError]:
        tree_res = git_source.list_tree(revision)
        if tree_res.is_err():
            return Err(tree_res.error)
        all_entries = tree_res.value

        spine_bytes = _read_optional(
            git_source, revision, all_entries, "dag/codex_spine.json"
        )
        if spine_bytes is not None:
            spine_res = parse_spine(spine_bytes)
            if spine_res.is_err():
                return Err(spine_res.error)
            rungs, spine_assignments = spine_res.value
        else:
            rungs, spine_assignments = (), {}

        if "dag/v2/manifest.json" in all_entries:
            v2_res = parse_dag_v2_bundle(revision, git_source, all_entries, spine_assignments)
            if v2_res.is_err():
                return Err(v2_res.error)
            v2_data = v2_res.value
            dag_schema_version = v2_data["dag_schema_version"]
            snapshot_seq = v2_data["snapshot_seq"]
            terms = v2_data["terms"]
            claims = v2_data["claims"]
            edges = v2_data["edges"]
            evidence = v2_data["evidence"]
            subject_systems = v2_data["subject_systems"]
            claim_subjects = v2_data["claim_subjects"]
            edges_v2 = v2_data["edges_v2"]
            edge_terms_docs = v2_data["edge_terms_docs"]
            artifact_locators = v2_data["artifact_locators"]
            gate_receipts = v2_data["gate_receipts"]
        else:
            dag_res = git_source.read_file(revision, "dag/derivation_dag.json")
            if dag_res.is_err():
                return Err(dag_res.error)
            parsed_dag_res = parse_dag(dag_res.value, all_entries, spine_assignments)
            if parsed_dag_res.is_err():
                return Err(parsed_dag_res.error)
            dag_schema_version = "1.0.0"
            snapshot_seq = 1
            terms, claims, edges, evidence = parsed_dag_res.value
            subject_systems = ()
            claim_subjects = ()
            edges_v2 = ()
            edge_terms_docs = ()
            artifact_locators = ()
            gate_receipts = ()

        dag_entries = {
            path: entry
            for path, entry in all_entries.items()
            if path.startswith("dag/")
        }
        layout_bytes = _read_optional(
            git_source, revision, all_entries, "dag/derivation_layout.tsv"
        )
        tracked_files = build_tracked_dag_files(dag_entries, evidence, layout_bytes)

        home = atlas_home(all_entries)
        steps_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/reconstruction_steps.tsv"
        )
        reading_steps = parse_reading_steps_tsv(steps_bytes) if steps_bytes else ()

        micro_steps: list[RungMicroStepRecord] = []
        for rung_key, rel_path in rung_micro_tsv_catalog():
            micro_bytes = _read_optional(git_source, revision, all_entries, f"{home}/{rel_path}")
            if micro_bytes:
                micro_steps.extend(parse_rung_micro_steps(rung_key, micro_bytes))

        open_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/reconstruction_open.tsv"
        )
        open_obligations = build_open_obligations(claims, evidence, open_bytes)

        claim_map_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/atlas_claim_map.yaml"
        )
        if claim_map_bytes:
            claim_map_rev, claim_map_links, atlas_passages = parse_claim_map_yaml(
                claim_map_bytes
            )
        else:
            claim_map_rev, claim_map_links, atlas_passages = None, (), ()

        atlas_md_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/atlas.md"
        )
        atlas_sections = (
            parse_atlas_markdown_sections(atlas_md_bytes) if atlas_md_bytes else ()
        )

        changelog_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/atlas_change_log.md"
        )
        changelog_entries = (
            parse_changelog_markdown(changelog_bytes) if changelog_bytes else ()
        )

        provenance_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/PROVENANCE.json"
        )
        provenance_entries = (
            parse_provenance_json(provenance_bytes) if provenance_bytes else ()
        )

        tfqm_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/reconstruction_tfqm.tsv"
        )
        tfqm_records = parse_tfqm_tsv(tfqm_bytes) if tfqm_bytes else ()

        tfqm_mig_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/tfqm_migration.md"
        )
        tfqm_migration_md = (
            tfqm_mig_bytes.decode("utf-8", errors="replace") if tfqm_mig_bytes else ""
        )

        readme_bytes = _read_optional(
            git_source, revision, all_entries, f"{home}/README.md"
        )
        atlas_readme_md = (
            readme_bytes.decode("utf-8", errors="replace") if readme_bytes else ""
        )

        wall_assets = collect_wall_assets(revision.sha, all_entries)

        # Collect cited paths from evidence + open_obligations for content-addressed blob catalog
        cited_paths: dict[str, GitTreeEntry] = {}
        for ev in evidence:
            if ev.resolved_path and ev.resolved_path in all_entries:
                cited_paths[ev.resolved_path] = all_entries[ev.resolved_path]
        for ob in open_obligations:
            for doc in ob.source_documents:
                base = doc.partition("#")[0]
                if base in all_entries:
                    cited_paths[base] = all_entries[base]

        blobs_by_oid: dict[str, BlobRecord] = {}
        for path, entry in sorted(cited_paths.items()):
            if entry.git_blob in blobs_by_oid:
                continue
            oversized = entry.byte_size > MAX_INLINE_BLOB_BYTES
            head_excerpt: str | None = None
            head_lines = 0
            if oversized:
                blob_res = git_source.read_blob(entry.git_blob)
                if blob_res.is_ok():
                    head_excerpt, head_lines = build_bounded_excerpt(blob_res.value)
            blobs_by_oid[entry.git_blob] = BlobRecord(
                git_blob=entry.git_blob,
                byte_size=entry.byte_size,
                content_type=content_type_for_path(path),
                storage_key=None if oversized else f"blobs/{entry.git_blob}",
                body_omitted=oversized,
                head_excerpt=head_excerpt,
                head_excerpt_lines=head_lines,
                sample_path=path,
                is_truncated=oversized,
            )

        return Ok(
            SnapshotBundle(
                revision=revision,
                claim_map_revision=claim_map_rev,
                preferred_path_rule="non_tfqm_shortest_lexicographic",
                terms=terms,
                claims=claims,
                edges=edges,
                evidence=evidence,
                blobs=tuple(blobs_by_oid.values()),
                files=tracked_files,
                rungs=rungs,
                reading_steps=reading_steps,
                rung_micro_steps=tuple(micro_steps),
                open_obligations=open_obligations,
                claim_map_links=claim_map_links,
                atlas_passages=atlas_passages,
                atlas_sections=atlas_sections,
                changelog_entries=changelog_entries,
                provenance_entries=provenance_entries,
                tfqm_records=tfqm_records,
                wall_assets=wall_assets,
                tfqm_migration_markdown=tfqm_migration_md,
                atlas_readme_markdown=atlas_readme_md,
                dag_schema_version=dag_schema_version,
                snapshot_seq=snapshot_seq,
                subject_systems=subject_systems,
                claim_subjects=claim_subjects,
                edges_v2=edges_v2,
                edge_terms_docs=edge_terms_docs,
                artifact_locators=artifact_locators,
                gate_receipts=gate_receipts,
            )
        )
