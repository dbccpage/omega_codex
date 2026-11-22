#!/usr/bin/env python3
"""Repeatable local Vertex AI Markdown export for Omega Codex derivations.

Reads the committed Git tree at `--revision` (defaults to `HEAD`) and produces:
- `vertex_ai_sections.jsonl` (UTF-8 JSONL): chunked Markdown sections with stable
  document and section IDs (independent of content edits), content SHA-256 digests,
  source revision, source path, heading breadcrumb, line span, role, edition,
  DAG status, claim IDs, `holds_on` terms, bucket, status_detail, evidence refs,
  and retrievable text prefixed with claim terms/context.
- `vertex_ai_manifest.jsonl` and `vertex_ai_manifest.tsv`: one coverage row for
  every tracked Markdown path under `dag/derivations/`, recording role, owners,
  edition, disposition, and either `exported_section_count` (>0), a resolvable
  `alias_target`, or a specific `exclusion_reason`.
"""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path


def slugify(text: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9]+", "-", text.strip().lower()).strip("-")
    return s or "section"


def classify_md(rel_path: str, owners: list[str], nodes_by_id: dict) -> tuple[str, str, str, str]:
    p = Path(rel_path)
    parts = rel_path.split("/")
    top = parts[2] if len(parts) > 3 else "<root>"
    name_low = p.name.lower()

    # Edition
    if top == "tfqm" or "/tfqm/" in rel_path or name_low.startswith("tfq"):
        edition = "tfqm_pinned"
    elif "/recovered_sources/" in rel_path or "/source/" in rel_path or "/original/" in rel_path:
        edition = "recovered_source"
    elif "/historical/" in rel_path or "/before_" in rel_path or top == "archive_review":
        edition = "archive_snapshot"
    elif any(o.startswith(("OWE-3", "OWE-4", "OWE-6")) for o in owners):
        edition = "historical_intake"
    else:
        edition = "active_codex"

    # Role
    if name_low == "claim_ledger.md":
        role = "generated_index"
    elif "review" in name_low or "audit" in name_low or "assessment" in name_low or top in {"architecture_review", "archive_review"}:
        role = "review"
    elif edition == "tfqm_pinned":
        role = "historical_archive"
    elif edition in {"recovered_source", "archive_snapshot"}:
        role = "source_material"
    else:
        role = "derivation_text"

    # DAG status
    if owners:
        statuses = set()
        for o in owners:
            n = nodes_by_id.get(o)
            if n:
                if n.get("status_detail") == "DERIVED_CONDITIONALLY":
                    statuses.add("DERIVED_CONDITIONALLY")
                else:
                    statuses.add(n.get("bucket", ""))
        if "DERIVED_CONDITIONALLY" in statuses:
            dag_status = "DERIVED_CONDITIONALLY"
        elif "DERIVED" in statuses:
            dag_status = "DERIVED"
        elif "OWED" in statuses:
            dag_status = "OWED"
        elif "IMAGINED" in statuses:
            dag_status = "IMAGINED"
        else:
            dag_status = "SUPPORT_ARTIFACT"
    else:
        m = re.match(r"^(der|owe|tfq|img)[-_]([0-9]+)", name_low)
        if m:
            prefix, num = m.group(1).upper(), m.group(2)
            cand = f"{prefix}-{int(num):02d}" if len(num) <= 2 else f"{prefix}-{num}"
            cand_raw = f"{prefix}-{num}"
            n = nodes_by_id.get(cand) or nodes_by_id.get(cand_raw)
            if n:
                dag_status = "DERIVED_CONDITIONALLY" if n.get("status_detail") == "DERIVED_CONDITIONALLY" else n["bucket"]
            elif prefix == "TFQ":
                dag_status = "TFQM_STAGE_RECORD"
            else:
                dag_status = "SUPPORT_ARTIFACT"
        elif edition == "tfqm_pinned":
            dag_status = "TFQM_STAGE_RECORD"
        else:
            dag_status = "SUPPORT_ARTIFACT"

    # Disposition
    if role == "generated_index" or (name_low == "readme.md" and edition == "active_codex"):
        disposition = "exported_canonical_index"
    elif edition in {"tfqm_pinned", "recovered_source", "archive_snapshot", "historical_intake"}:
        disposition = "exported_historical_or_pinned_edition"
    elif owners:
        disposition = "exported_active_owned"
    else:
        disposition = "exported_support_or_stage_dossier"

    return role, edition, dag_status, disposition


def split_markdown_sections(md_text: str) -> list[dict]:
    """Split Markdown at meaningful heading boundaries (#, ##, ###) while keeping
    fenced code blocks (``` / ~~~), display math blocks ($$), and tables intact.
    """
    lines = md_text.splitlines()
    if not lines:
        return [{
            "heading_path": ["Document"],
            "heading": "Document",
            "line_span": [1, 1],
            "body": "",
        }]

    sections = []
    in_fence = False
    fence_marker = ""
    in_math = False
    heading_stack = {}  # level -> heading text

    cur_start = 1
    cur_lines = []
    cur_heading = "Preamble"
    cur_path = ["Preamble"]

    heading_re = re.compile(r"^(#{1,3})\s+(.+?)\s*$")

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        # Toggle code fence
        if stripped.startswith("```") or stripped.startswith("~~~"):
            marker = stripped[:3]
            if not in_fence:
                in_fence = True
                fence_marker = marker
            elif stripped.startswith(fence_marker):
                in_fence = False
                fence_marker = ""
            cur_lines.append(line)
            continue

        # Toggle display math block $$
        if not in_fence and stripped.startswith("$$"):
            # If line is just $$ or opens/closes block math
            if stripped == "$$" or stripped.count("$$") == 1:
                in_math = not in_math
            cur_lines.append(line)
            continue

        if not in_fence and not in_math:
            m = heading_re.match(line)
            if m:
                # Flush previous section if non-empty
                body_text = "\n".join(cur_lines).strip()
                if body_text:
                    sections.append({
                        "heading_path": list(cur_path),
                        "heading": cur_heading,
                        "line_span": [cur_start, idx - 1],
                        "body": body_text,
                    })
                level = len(m.group(1))
                htitle = m.group(2).strip()
                heading_stack[level] = htitle
                for k in list(heading_stack.keys()):
                    if k > level:
                        del heading_stack[k]
                cur_path = [heading_stack[k] for k in sorted(heading_stack.keys())]
                cur_heading = htitle
                cur_start = idx
                cur_lines = [line]
                continue

        cur_lines.append(line)

    body_text = "\n".join(cur_lines).strip()
    if body_text or not sections:
        sections.append({
            "heading_path": list(cur_path),
            "heading": cur_heading,
            "line_span": [cur_start, len(lines)],
            "body": body_text,
        })

    return sections


def extract_claim_ids(text: str, file_owners: list[str], rel_path: str) -> list[str]:
    found = set(file_owners)
    for m in re.finditer(r"\b(DER|OWE|TFQ|IMG)[-_]([0-9]{1,5})\b", text, re.IGNORECASE):
        prefix = m.group(1).upper()
        num = m.group(2)
        if prefix in {"DER", "OWE", "IMG"} and len(num) == 1:
            cid = f"{prefix}-0{num}"
        else:
            cid = f"{prefix}-{num}"
        found.add(cid)
    m_file = re.match(r"^(der|owe|tfq|img)[-_]([0-9]+)", Path(rel_path).name.lower())
    if m_file:
        prefix = m_file.group(1).upper()
        num = m_file.group(2)
        if prefix in {"DER", "OWE", "IMG"} and len(num) == 1:
            found.add(f"{prefix}-0{num}")
        else:
            found.add(f"{prefix}-{num}")
    return sorted(found)


def main():
    parser = argparse.ArgumentParser(description="Build local Vertex AI Markdown export from committed revision.")
    parser.add_argument("--revision", default="HEAD", help="Git revision to export (default: HEAD)")
    parser.add_argument(
        "--output-dir",
        default="/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/cae1a95f-4b7a-4f1c-8ae0-e0b0cd7fc3f4/scratch/vertex_ai_export",
        help="Output directory outside derivation source tree",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parents[2]
    commit_sha = subprocess.check_output(
        ["git", "rev-parse", args.revision], cwd=repo_root, text=True
    ).strip()

    dag_raw = subprocess.check_output(
        ["git", "show", f"{commit_sha}:dag/derivation_dag.json"], cwd=repo_root
    ).decode("utf-8")
    dag = json.loads(dag_raw)
    nodes_by_id = {n["id"]: n for n in dag["nodes"]}

    reloc_raw = subprocess.check_output(
        ["git", "show", f"{commit_sha}:dag/derivations/lean_receipt_relocations.json"], cwd=repo_root
    ).decode("utf-8")
    reloc_map = json.loads(reloc_raw)
    reloc_rev = defaultdict(list)
    for k, v in reloc_map.items():
        reloc_rev[v].append(k)

    # Map file -> owners from derivation_dag.json
    file_owners = defaultdict(set)
    for n in dag["nodes"]:
        nid = n["id"]
        arts = n.get("artifacts", {})
        for d in arts.get("doc_refs", []):
            file_owners[d].add(nid)
        if arts.get("derivation_md"):
            file_owners[arts["derivation_md"]].add(nid)
        if arts.get("receipt_json"):
            r = arts["receipt_json"]
            file_owners[r].add(nid)
            for orig in reloc_rev.get(r, []):
                file_owners[orig].add(nid)

    # Enumerate tracked Markdown files under dag/derivations/ at commit_sha
    ls_out = subprocess.check_output(
        ["git", "ls-tree", "-r", "-z", commit_sha, "--", "dag/derivations/"],
        cwd=repo_root,
    ).decode("utf-8")

    md_entries = []
    for entry in ls_out.split("\0"):
        if not entry:
            continue
        meta, path = entry.split("\t", 1)
        if path.lower().endswith(".md"):
            _, _, blob_sha = meta.split(" ")
            md_entries.append((path, blob_sha))
    md_entries.sort(key=lambda x: x[0])

    # First pass: compute SHA-256 and owners/edition per path to detect byte-identical copies
    path_bytes = {}
    path_sha256 = {}
    sha_to_paths = defaultdict(list)
    for path, _ in md_entries:
        raw = subprocess.check_output(
            ["git", "show", f"{commit_sha}:{path}"], cwd=repo_root
        )
        path_bytes[path] = raw
        h = hashlib.sha256(raw).hexdigest()
        path_sha256[path] = h
        sha_to_paths[h].append(path)

    out_dir = Path(args.output_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    sections_path = out_dir / "vertex_ai_sections.jsonl"
    manifest_jsonl_path = out_dir / "vertex_ai_manifest.jsonl"
    manifest_tsv_path = out_dir / "vertex_ai_manifest.tsv"

    total_sections = 0
    manifest_rows = []

    with sections_path.open("w", encoding="utf-8", newline="\n") as sec_f:
        for path, _ in md_entries:
            raw = path_bytes[path]
            h = path_sha256[path]
            owners = sorted(file_owners.get(path, set()))
            role, edition, dag_status, disposition = classify_md(path, owners, nodes_by_id)

            # Check if this file is a byte-identical copy of an earlier path with the SAME owners and SAME edition
            dup_group = sha_to_paths[h]
            canonical_dup = dup_group[0]
            alias_target = None
            if path != canonical_dup:
                canon_owners = sorted(file_owners.get(canonical_dup, set()))
                _, canon_edition, _, _ = classify_md(canonical_dup, canon_owners, nodes_by_id)
                if owners == canon_owners and edition == canon_edition:
                    alias_target = canonical_dup

            doc_id = f"doc:{path}"
            text_str = raw.decode("utf-8", errors="replace")

            if not text_str.strip():
                manifest_rows.append({
                    "path": path,
                    "doc_id": doc_id,
                    "source_revision": commit_sha,
                    "sha256": h,
                    "role": role,
                    "owners": owners,
                    "edition": edition,
                    "dag_status": dag_status,
                    "disposition": "excluded_empty_markdown",
                    "exported_section_count": 0,
                    "alias_target": None,
                    "exclusion_reason": "Empty Markdown file (0 non-whitespace bytes)",
                })
                continue

            if alias_target is not None:
                # Byte-identical duplicate with identical owners and edition: resolve via alias_target
                manifest_rows.append({
                    "path": path,
                    "doc_id": doc_id,
                    "source_revision": commit_sha,
                    "sha256": h,
                    "role": role,
                    "owners": owners,
                    "edition": edition,
                    "dag_status": dag_status,
                    "disposition": "aliased_byte_identical_copy",
                    "exported_section_count": 0,
                    "alias_target": alias_target,
                    "exclusion_reason": None,
                })
                continue

            raw_sections = split_markdown_sections(text_str)
            slug_counts = defaultdict(int)
            exported_count = 0

            for sec in raw_sections:
                base_slug = slugify("-".join(sec["heading_path"]))
                slug_counts[base_slug] += 1
                occ = slug_counts[base_slug]
                sec_slug = base_slug if occ == 1 else f"{base_slug}-{occ}"
                section_id = f"{doc_id}#{sec_slug}"

                sec_claims = extract_claim_ids(sec["body"], owners, path)
                # Gather holds_on terms, buckets, status_details, and evidence_refs across relevant claims
                holds_on_set = []
                holds_seen = set()
                claim_statuses = {}
                evidence_refs = []
                ev_seen = set()

                for cid in sec_claims:
                    cn = nodes_by_id.get(cid)
                    if not cn:
                        continue
                    for term in cn.get("holds_on", []):
                        if term not in holds_seen:
                            holds_seen.add(term)
                            holds_on_set.append(term)
                    claim_statuses[cid] = {
                        "bucket": cn.get("bucket"),
                        "status_detail": cn.get("status_detail"),
                        "holds_on": cn.get("holds_on", []),
                    }
                    arts = cn.get("artifacts", {})
                    for k in ("lean_file", "receipt_json"):
                        val = arts.get(k)
                        if val and val not in ev_seen:
                            ev_seen.add(val)
                            evidence_refs.append(val)
                    for rc in arts.get("rust_checks", [])[:4]:
                        if rc not in ev_seen:
                            ev_seen.add(rc)
                            evidence_refs.append(rc)

                terms_banner = ", ".join(holds_on_set) if holds_on_set else "none declared"
                claims_banner = ", ".join(
                    f"{cid} ({claim_statuses[cid]['bucket']}:{claim_statuses[cid]['status_detail']})"
                    if cid in claim_statuses else cid
                    for cid in sec_claims[:12]
                ) or "none"
                if len(sec_claims) > 12:
                    claims_banner += f" (+{len(sec_claims) - 12} more)"

                context_header = (
                    f"[Source: {path} (lines {sec['line_span'][0]}-{sec['line_span'][1]}) | "
                    f"Revision: {commit_sha[:12]} | Edition: {edition} | Role: {role} | "
                    f"Evidential Status: {dag_status} | Claims: {claims_banner} | "
                    f"Terms (holds_on): {terms_banner}]\n\n"
                )
                retrievable_text = context_header + sec["body"]
                content_digest = hashlib.sha256(retrievable_text.encode("utf-8")).hexdigest()

                record = {
                    "doc_id": doc_id,
                    "section_id": section_id,
                    "source_revision": commit_sha,
                    "source_path": path,
                    "source_blob_sha256": h,
                    "heading_path": sec["heading_path"],
                    "line_span": sec["line_span"],
                    "role": role,
                    "edition": edition,
                    "dag_status": dag_status,
                    "claim_ids": sec_claims,
                    "claim_statuses": claim_statuses,
                    "holds_on": holds_on_set,
                    "evidence_refs": evidence_refs,
                    "content_sha256": content_digest,
                    "text": retrievable_text,
                }
                sec_f.write(json.dumps(record, ensure_ascii=False, sort_keys=True) + "\n")
                exported_count += 1
                total_sections += 1

            manifest_rows.append({
                "path": path,
                "doc_id": doc_id,
                "source_revision": commit_sha,
                "sha256": h,
                "role": role,
                "owners": owners,
                "edition": edition,
                "dag_status": dag_status,
                "disposition": disposition,
                "exported_section_count": exported_count,
                "alias_target": None,
                "exclusion_reason": None,
            })

    with manifest_jsonl_path.open("w", encoding="utf-8", newline="\n") as mf:
        for r in manifest_rows:
            mf.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")

    with manifest_tsv_path.open("w", encoding="utf-8", newline="\n") as tf:
        writer = csv.writer(tf, delimiter="\t", lineterminator="\n")
        writer.writerow([
            "path", "doc_id", "source_revision", "sha256", "role", "owners",
            "edition", "dag_status", "disposition", "exported_section_count",
            "alias_target", "exclusion_reason"
        ])
        for r in manifest_rows:
            writer.writerow([
                r["path"],
                r["doc_id"],
                r["source_revision"],
                r["sha256"],
                r["role"],
                ",".join(r["owners"]),
                r["edition"],
                r["dag_status"],
                r["disposition"],
                r["exported_section_count"],
                r["alias_target"] or "",
                r["exclusion_reason"] or "",
            ])

    sec_sha = hashlib.sha256(sections_path.read_bytes()).hexdigest()
    man_sha = hashlib.sha256(manifest_jsonl_path.read_bytes()).hexdigest()
    summary = {
        "source_revision": commit_sha,
        "tracked_markdown_files": len(md_entries),
        "manifest_rows": len(manifest_rows),
        "exported_files": sum(1 for r in manifest_rows if r["exported_section_count"] > 0),
        "aliased_files": sum(1 for r in manifest_rows if r["alias_target"]),
        "excluded_files": sum(1 for r in manifest_rows if r["exclusion_reason"]),
        "total_exported_sections": total_sections,
        "sections_jsonl_sha256": sec_sha,
        "manifest_jsonl_sha256": man_sha,
    }
    (out_dir / "export_summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
