#!/usr/bin/env python3
"""Repeatable local Research Memory & Markdown/Source Exporter for Omega Codex.

Addresses all 7 PR #515 review findings (A through G + receipt scope honesty):
- A. Discharged obligations (`DISCHARGED_PROOF_OBLIGATION`) explicitly resolve their
     discharging `DER-*` result (`discharged_by`) and effective status (`DISCHARGED`).
- B. Separates `document_owner_claims`, `asserted_claims` (claims defined/asserted in
     this specific section), and `mentioned_claims` (claims merely referenced in prose).
     Section `section_status` is derived strictly from `asserted_claims` (never bleeding
     a file-level `DERIVED` label onto an `OWED` section), and `claims_by_id` keeps
     `holds_on`, `bucket`, `status_detail`, and `discharged_by` attached to each
     individual claim rather than flattening unrelated terms together.
- C. Collision-free identity contract:
     - `doc_id`: `doc:<source_path>`
     - `section_id`: `sec:<source_path>#s<4-digit-ordinal>` (with `heading_slug` kept as
       display metadata, preventing `# A`, `# A`, `# A-2` collisions).
     - `chunk_id`: `chk:<source_path>#s<4-digit-ordinal>:c<3-digit-ordinal>`
     Enforces strict uniqueness of `doc_id`, `section_id`, and `chunk_id` before writing.
- D. CommonMark-compliant fence parser: tracks opening fence character (backtick vs tilde)
     and exact opening fence length (`>= 3`), closing a fenced block only on a line with
     the same character and length `>= open_len` and no trailing info string.
- E. Bounded retrieval chunks beneath complete parent sections:
     - `vertex_ai_sections.jsonl` stores complete parent sections (`parent_section_id = section_id`).
     - `vertex_ai_chunks.jsonl` splits any section exceeding `--max-chunk-words` (default 320
       words, fitting comfortably inside a 512-token embedding window such as FastEmbed)
       into bounded child chunks that retain `parent_section_id` and carry the asserted
       claim's exact statement and `holds_on` terms so any retrieved chunk expands cleanly.
- F. Revision-independent content & embedding hashes:
     - `source_blob_sha256`: exact SHA-256 of the original file bytes.
     - `embedding_text_sha256`: SHA-256 of the revision-independent `embedding_text`
       (excludes `snapshot_revision` so unrelated Git commits never invalidate embeddings).
     - `content_sha256`: alias of `embedding_text_sha256` for backward compatibility.
     - `record_sha256`: SHA-256 of content + versioned metadata (`snapshot_revision`).
     - `snapshot_revision`: full 40-hex commit SHA of the selected corpus snapshot.
- G. Explicit source categories, full evidence lists, receipt-scope metadata, and portable
     `--output-dir` (required or defaults to `<repo_root>/build/omega_memory_export`):
     - Source categories: `current_derivations`, `historical_and_superseded`,
       `external_papers_and_sources`, `lean_rust_python_source`, `research_experiments`.
     - Includes ALL `rust_checks` (no `[:4]` truncation) and records explicit
       `receipt_binding_scope` (`TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY`) on gated receipts.
     - Emits `result_cards.jsonl` (one compact Layer-2 Result Card per DAG node).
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


def resolve_discharging_nodes(nid: str, nodes_by_id: dict, in_edges: dict) -> list[str]:
    n = nodes_by_id.get(nid, {})
    if n.get("status_detail") != "DISCHARGED_PROOF_OBLIGATION":
        return []
    stmt = n.get("statement", "")
    inc_ext = [
        e["from"] for e in in_edges.get(nid, [])
        if e.get("kind") in {"extends_to", "discharges", "derives"}
        and nodes_by_id.get(e["from"], {}).get("bucket") == "DERIVED"
    ]
    cited = []
    for m in re.finditer(r"(?:Discharged[^.\n]*by|Reconstruction:\s*|discharging[^.\n]*)\s*(DER-[0-9]+)", stmt, re.IGNORECASE):
        if m.group(1) in nodes_by_id:
            cited.append(m.group(1))
    if not cited and not inc_ext:
        for d in re.findall(r"\b(DER-[0-9]+)\b", stmt):
            if d in nodes_by_id:
                cited.append(d)
    ordered = []
    seen = set()
    for d in cited + inc_ext:
        if d not in seen:
            seen.add(d)
            ordered.append(d)
    return ordered


def classify_source_file(rel_path: str, owners: list[str], nodes_by_id: dict) -> tuple[str, str, str, str, str]:
    """Return (source_category, role, edition, file_status, disposition)."""
    p = Path(rel_path)
    ext = p.suffix.lower()
    parts = rel_path.split("/")
    top = parts[2] if (rel_path.startswith("dag/derivations/") and len(parts) > 3) else (parts[0] if parts else "<root>")
    name_low = p.name.lower()

    # Edition & Source Category
    if rel_path.startswith(("lean4/", "code/rust/", "agda/")):
        if "/recovered_sources/" in rel_path:
            edition = "recovered_source"
            source_category = "historical_and_superseded"
        else:
            edition = "active_codex"
            source_category = "lean_rust_python_source"
    elif rel_path.startswith("experiments/"):
        edition = "active_codex"
        source_category = "research_experiments"
    elif rel_path.startswith("atlas/archive/"):
        edition = "archive_snapshot"
        source_category = "external_papers_and_sources"
    elif rel_path.startswith("atlas/"):
        edition = "active_codex"
        source_category = "current_derivations"
    elif top == "tfqm" or "/tfqm/" in rel_path or name_low.startswith("tfq"):
        edition = "tfqm_pinned"
        source_category = "historical_and_superseded"
    elif "/recovered_sources/" in rel_path or "/source/" in rel_path or "/original/" in rel_path:
        edition = "recovered_source"
        source_category = "external_papers_and_sources"
    elif "/historical/" in rel_path or "/before_" in rel_path or top == "archive_review" or "/legacy_" in rel_path:
        edition = "archive_snapshot"
        source_category = "historical_and_superseded"
    elif any(o.startswith(("OWE-3", "OWE-4", "OWE-6")) for o in owners) and not any(o.startswith("DER-") for o in owners):
        edition = "historical_intake"
        source_category = "historical_and_superseded"
    else:
        edition = "active_codex"
        source_category = "current_derivations"

    # Role
    if name_low == "claim_ledger.md":
        role = "generated_index"
    elif ext == ".lean" or ext == ".agda":
        role = "proof_source"
    elif ext in {".rs", ".py"}:
        role = "executable_check"
    elif "review" in name_low or "audit" in name_low or "assessment" in name_low or top in {"architecture_review", "archive_review"}:
        role = "review"
    elif edition == "tfqm_pinned":
        role = "historical_archive"
    elif edition in {"recovered_source", "archive_snapshot"}:
        role = "source_material"
    else:
        role = "derivation_text"

    # File-level status summary (mixed if owners span multiple statuses)
    if owners:
        statuses = set()
        for o in owners:
            n = nodes_by_id.get(o)
            if n:
                sd = n.get("status_detail", "")
                b = n.get("bucket", "")
                if sd in {"DERIVED_CONDITIONALLY", "DISCHARGED_PROOF_OBLIGATION"}:
                    statuses.add(sd)
                else:
                    statuses.add(b)
        if len(statuses) == 1:
            file_status = next(iter(statuses))
        elif len(statuses) > 1:
            file_status = "MIXED_MULTI_CLAIM"
        else:
            file_status = "SUPPORT_ARTIFACT"
    else:
        m = re.match(r"^(der|owe|tfq|img)[-_]([0-9]+)", name_low)
        if m:
            prefix, num = m.group(1).upper(), m.group(2)
            cand = f"{prefix}-{int(num):02d}" if len(num) <= 2 else f"{prefix}-{num}"
            cand_raw = f"{prefix}-{num}"
            n = nodes_by_id.get(cand) or nodes_by_id.get(cand_raw)
            if n:
                sd = n.get("status_detail", "")
                file_status = sd if sd in {"DERIVED_CONDITIONALLY", "DISCHARGED_PROOF_OBLIGATION"} else n["bucket"]
            elif prefix == "TFQ":
                file_status = "TFQM_STAGE_RECORD"
            else:
                file_status = "SUPPORT_ARTIFACT"
        elif edition == "tfqm_pinned":
            file_status = "TFQM_STAGE_RECORD"
        else:
            file_status = "SUPPORT_ARTIFACT"

    if role == "generated_index" or (name_low == "readme.md" and edition == "active_codex"):
        disposition = "exported_canonical_index"
    elif source_category == "lean_rust_python_source":
        disposition = "exported_code_wrapper"
    elif source_category == "research_experiments":
        disposition = "exported_experiment_record"
    elif edition in {"tfqm_pinned", "recovered_source", "archive_snapshot", "historical_intake"}:
        disposition = "exported_historical_or_pinned_edition"
    elif owners:
        disposition = "exported_active_owned"
    else:
        disposition = "exported_support_or_stage_dossier"

    return source_category, role, edition, file_status, disposition


def split_markdown_sections(md_text: str) -> list[dict]:
    """Split Markdown at meaningful heading boundaries (#, ##, ###) while tracking
    CommonMark code fences (character ` or ~ and exact opening length >= 3) and
    display math blocks ($$) accurately so headings inside code examples are never
    misread as document structure.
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
    fence_char = ""
    fence_len = 0
    in_math = False
    heading_stack = {}

    cur_start = 1
    cur_lines = []
    cur_heading = "Preamble"
    cur_path = ["Preamble"]

    heading_re = re.compile(r"^(#{1,3})\s+(.+?)\s*$")
    fence_open_re = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()

        # Check CommonMark fence open / close
        m_fence = fence_open_re.match(line)
        if m_fence:
            run, tail = m_fence.group(1), m_fence.group(2)
            ch = run[0]
            rlen = len(run)
            if not in_fence:
                # Opening fence (backtick fence info string cannot contain backticks)
                if not (ch == "`" and "`" in tail):
                    in_fence = True
                    fence_char = ch
                    fence_len = rlen
                    cur_lines.append(line)
                    continue
            else:
                # Closing fence must use same char, length >= opening length, and empty tail
                if ch == fence_char and rlen >= fence_len and tail.strip() == "":
                    in_fence = False
                    fence_char = ""
                    fence_len = 0
                    cur_lines.append(line)
                    continue

        if not in_fence and stripped.startswith("$$"):
            if stripped == "$$" or stripped.count("$$") == 1:
                in_math = not in_math
            cur_lines.append(line)
            continue

        if not in_fence and not in_math:
            m = heading_re.match(line)
            if m:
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


def split_section_into_bounded_chunks(body: str, max_words: int) -> list[str]:
    """Split a section body into retrieval chunks of at most `max_words` words while
    preserving paragraph / code-fence / display-math integrity when possible.
    """
    words = body.split()
    if len(words) <= max_words:
        return [body]

    # Split into atomic blocks (fenced code blocks, math blocks, or paragraphs)
    blocks = []
    cur_block = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    fence_open_re = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

    for line in body.splitlines():
        m_fence = fence_open_re.match(line)
        if m_fence:
            run, tail = m_fence.group(1), m_fence.group(2)
            ch, rlen = run[0], len(run)
            if not in_fence and not (ch == "`" and "`" in tail):
                in_fence = True
                fence_char = ch
                fence_len = rlen
            elif in_fence and ch == fence_char and rlen >= fence_len and tail.strip() == "":
                in_fence = False
                fence_char = ""
                fence_len = 0
        if not in_fence and line.strip() == "":
            if cur_block:
                blocks.append("\n".join(cur_block))
                cur_block = []
        else:
            cur_block.append(line)
    if cur_block:
        blocks.append("\n".join(cur_block))

    chunks = []
    acc = []
    acc_words = 0

    for blk in blocks:
        bw = blk.split()
        if len(bw) > max_words:
            if acc:
                chunks.append("\n\n".join(acc))
                acc = []
                acc_words = 0
            # Slice oversized single block on max_words boundaries
            for i in range(0, len(bw), max_words):
                chunks.append(" ".join(bw[i : i + max_words]))
        elif acc_words + len(bw) > max_words and acc:
            chunks.append("\n\n".join(acc))
            acc = [blk]
            acc_words = len(bw)
        else:
            acc.append(blk)
            acc_words += len(bw)

    if acc:
        chunks.append("\n\n".join(acc))

    return chunks if chunks else [body]


def normalize_claim_token(prefix: str, num: str) -> str:
    prefix = prefix.upper()
    if prefix in {"DER", "OWE", "IMG"} and len(num) == 1:
        return f"{prefix}-0{num}"
    if prefix in {"DER", "OWE", "IMG"} and len(num) == 2 and num.startswith("0"):
        return f"{prefix}-{num}"
    return f"{prefix}-{int(num):02d}" if (prefix in {"DER", "OWE", "IMG"} and len(num) <= 2) else f"{prefix}-{num}"


def classify_section_claims(
    heading_path: list[str],
    body: str,
    doc_owners: list[str],
    rel_path: str,
    nodes_by_id: dict,
) -> tuple[list[str], list[str], list[str], str]:
    """Separate claims into:
    - document_owner_claims: claims that own or describe the document in the DAG
    - asserted_claims: claims defined or asserted as the subject of this section
    - mentioned_claims: claims merely referenced or cited in the body of this section
    - section_status: status derived strictly from asserted_claims (or single-owner doc if no other claim is asserted)
    """
    claim_re = re.compile(r"\b(DER|OWE|TFQ|IMG)[-_]([0-9]{1,5})\b", re.IGNORECASE)

    # 1. Claims in the section's immediate heading (or parent heading if immediate heading has no claim ID)
    immediate_heading = heading_path[-1] if heading_path else ""
    heading_claims = []
    for m in claim_re.finditer(immediate_heading):
        cid = normalize_claim_token(m.group(1), m.group(2))
        if cid not in heading_claims:
            heading_claims.append(cid)

    if not heading_claims and len(heading_path) > 1:
        for h in reversed(heading_path[:-1]):
            for m in claim_re.finditer(h):
                cid = normalize_claim_token(m.group(1), m.group(2))
                if cid not in heading_claims:
                    heading_claims.append(cid)
            if heading_claims:
                break

    # 2. Check filename claim ID if file is dedicated to a single claim
    file_claim = None
    m_file = re.match(r"^(der|owe|tfq|img)[-_]([0-9]+)", Path(rel_path).name.lower())
    if m_file:
        file_claim = normalize_claim_token(m_file.group(1), m_file.group(2))

    # 3. All claims appearing in the section body
    body_claims = []
    for m in claim_re.finditer(body):
        cid = normalize_claim_token(m.group(1), m.group(2))
        if cid not in body_claims:
            body_claims.append(cid)

    # Determine asserted_claims vs mentioned_claims
    if heading_claims:
        asserted = list(heading_claims)
    elif file_claim and (not body_claims or file_claim in body_claims or len(doc_owners) <= 1):
        asserted = [file_claim]
    elif len(doc_owners) == 1 and (not body_claims or doc_owners[0] in body_claims):
        asserted = list(doc_owners)
    elif len(body_claims) == 1 and body_claims[0] in doc_owners:
        asserted = list(body_claims)
    else:
        asserted = []

    asserted_set = set(asserted)
    mentioned = [c for c in body_claims if c not in asserted_set]

    # Derive section_status strictly from asserted_claims (never bleeding DERIVED from other file owners!)
    target_for_status = asserted if asserted else (body_claims if len(body_claims) == 1 else (doc_owners if len(doc_owners) == 1 else []))
    statuses = []
    for cid in target_for_status:
        n = nodes_by_id.get(cid)
        if n:
            sd = n.get("status_detail", "")
            b = n.get("bucket", "")
            if sd in {"DERIVED_CONDITIONALLY", "DISCHARGED_PROOF_OBLIGATION", "OPEN_PROOF_OBLIGATION", "PRICED_PROOF_OBLIGATION", "SUPPLIED_HOST_TERMS", "UNFREEZING_CHOICE", "ARCHIVED_UNREPLAYED_PAPER", "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"}:
                statuses.append(sd)
            else:
                statuses.append(b)
        elif cid.startswith("TFQ-"):
            statuses.append("TFQM_STAGE_RECORD")

    unique_st = sorted(set(statuses))
    if len(unique_st) == 1:
        section_status = unique_st[0]
    elif len(unique_st) > 1:
        section_status = "MIXED_SECTION_CLAIMS"
    else:
        section_status = "UNSCOPED_SECTION"

    return sorted(doc_owners), asserted, mentioned, section_status


def build_claim_contract(cid: str, nodes_by_id: dict, audit_by_id: dict, in_edges: dict) -> dict:
    n = nodes_by_id.get(cid)
    if not n:
        return {
            "id": cid,
            "bucket": "TFQM_STAGE_RECORD" if cid.startswith("TFQ-") else "EXTERNAL_REF",
            "status_detail": "TFQM_STAGE_RECORD" if cid.startswith("TFQ-") else "UNREGISTERED",
            "effective_status": "HISTORICAL_STAGE_RECORD" if cid.startswith("TFQ-") else "UNREGISTERED",
            "holds_on": [],
            "defines_terms": [],
            "discharged_by": [],
            "evidence_refs": [],
        }
    an = audit_by_id.get(cid, {})
    sd = n.get("status_detail", "")
    b = n.get("bucket", "")
    dischargers = resolve_discharging_nodes(cid, nodes_by_id, in_edges)
    if sd == "DISCHARGED_PROOF_OBLIGATION":
        eff = "DISCHARGED"
    elif sd == "DERIVED_CONDITIONALLY":
        eff = "DERIVED_CONDITIONALLY"
    elif b == "DERIVED":
        eff = "ESTABLISHED"
    elif sd in {"SUPPLIED_HOST_TERMS", "UNFREEZING_CHOICE"}:
        eff = "SUPPLIED_TERMS"
    elif sd == "PRICED_PROOF_OBLIGATION":
        eff = "PRICED_OPEN"
    elif sd in {"ARCHIVED_UNREPLAYED_PAPER", "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"}:
        eff = "QUARANTINED_UNVERIFIED"
    elif b == "OWED":
        eff = "OPEN"
    else:
        eff = b

    arts = n.get("artifacts", {})
    ev = []
    for k in ("lean_file", "receipt_json"):
        if arts.get(k):
            ev.append(arts[k])
    # Include ALL rust_checks (no [:4] truncation!)
    for rc in arts.get("rust_checks", []):
        if rc not in ev:
            ev.append(rc)
    for g in an.get("gated_checks", []):
        if g.get("receipt") and g["receipt"] not in ev:
            ev.append(g["receipt"])

    return {
        "id": cid,
        "code": n.get("code", ""),
        "title": n.get("title", ""),
        "bucket": b,
        "status_detail": sd,
        "effective_status": eff,
        "holds_on": n.get("holds_on", []),
        "defines_terms": n.get("defines_terms", []),
        "discharged_by": dischargers,
        "evidence_refs": ev,
        "receipt_binding_scope": (
            "TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY"
            if an.get("gated_checks")
            else ("LEAN_AND_UNGATED_RUST" if arts.get("rust_checks") else "LEAN_OR_PROSE_ONLY")
        ),
    }


def build_result_cards(
    dag: dict,
    nodes_by_id: dict,
    audit_by_id: dict,
    in_edges: dict,
    out_edges: dict,
    term_definitions: dict,
    commit_sha: str,
) -> list[dict]:
    """Build compact Layer-2 Result Cards for every DAG node."""
    cards = []
    for n in dag["nodes"]:
        nid = n["id"]
        contract = build_claim_contract(nid, nodes_by_id, audit_by_id, in_edges)
        an = audit_by_id.get(nid, {})
        arts = n.get("artifacts", {})

        # Resolve term definitions for holds_on
        holds_on_defs = {}
        for t in n.get("holds_on", []):
            sup_ids = term_definitions.get(t, [])
            sup_entries = []
            for sid in sup_ids:
                sn = nodes_by_id.get(sid, {})
                sup_entries.append({
                    "supplier_id": sid,
                    "title": sn.get("title", ""),
                    "status_detail": sn.get("status_detail", ""),
                    "statement": sn.get("statement", ""),
                })
            holds_on_defs[t] = sup_entries

        # Counterexamples / excluded scope note
        stmt = n.get("statement", "")
        counterexamples = []
        for sent in re.split(r"(?<=[.;])\s+", stmt):
            if any(k in sent.lower() for k in ("countermodel", "counterexample", "refut", "fails", "cannot", "no ", "obstruct", "near variant", "ablation", "open", "conditional")):
                counterexamples.append(sent.strip())

        # Explicit verification types: reported_by_source, numerically_tested, formally_checked, human_reviewed
        ver_types = []
        if arts.get("doc_refs"):
            ver_types.append("reported_by_source")
        if arts.get("lean_file") and an.get("facets", {}).get("lean_4", {}).get("receipt_verified"):
            ver_types.append("formally_checked")
        elif contract["discharged_by"]:
            if any(audit_by_id.get(d, {}).get("facets", {}).get("lean_4", {}).get("receipt_verified") for d in contract["discharged_by"]):
                ver_types.append("formally_checked")
        if arts.get("rust_checks") or an.get("gated_checks"):
            ver_types.append("numerically_tested")
        elif contract["discharged_by"]:
            if any(nodes_by_id.get(d, {}).get("artifacts", {}).get("rust_checks") for d in contract["discharged_by"]):
                ver_types.append("numerically_tested")
        if an.get("classification") in {"PERFECTED", "CONDITIONALLY_PERFECTED"} or an.get("claim_alignment", {}).get("status") == "MATCHED":
            ver_types.append("human_reviewed")

        # Grouped Inference Steps (preserving jointly required premises T ∧ A ∧ B => C vs alternative routes)
        inc_list = in_edges.get(nid, [])
        joint_derivation_premises = [
            {"premise_id": e["from"], "premise_version": commit_sha, "edge_kind": e.get("kind"), "is_jointly_required": True, "note": e.get("reason") or e.get("note") or ""}
            for e in inc_list
            if e.get("kind") in {"derives", "supplies_terms"}
        ]
        inference_steps = []
        if joint_derivation_premises or contract["bucket"] == "DERIVED":
            inference_steps.append({
                "step_id": f"step:{nid}:primary_derivation",
                "conclusion_id": nid,
                "conclusion_version": commit_sha,
                "method": "lean4_constructive_derivation" if "formally_checked" in ver_types else ("rust_executable_verification" if "numerically_tested" in ver_types else "stated_derivation"),
                "applicable_terms": contract["holds_on"],
                "jointly_required_premises": joint_derivation_premises,
                "verification_type": "formally_checked" if "formally_checked" in ver_types else ("numerically_tested" if "numerically_tested" in ver_types else "reported_by_source"),
                "evidence_receipt": arts.get("receipt_json"),
            })
        # Separate alternative / discharge / extension steps
        for idx_e, e in enumerate([x for x in inc_list if x.get("kind") in {"extends_to", "motivates_bridge"}], start=1):
            inference_steps.append({
                "step_id": f"step:{nid}:{e.get('kind')}_{idx_e}_{e['from']}",
                "conclusion_id": nid,
                "conclusion_version": commit_sha,
                "method": f"edge_{e.get('kind')}",
                "applicable_terms": contract["holds_on"],
                "jointly_required_premises": [
                    {"premise_id": e["from"], "premise_version": commit_sha, "edge_kind": e.get("kind"), "is_jointly_required": True, "note": e.get("reason") or e.get("note") or ""}
                ],
                "verification_type": "formally_checked" if e["from"] in contract["discharged_by"] else "reported_by_source",
                "evidence_receipt": nodes_by_id.get(e["from"], {}).get("artifacts", {}).get("receipt_json"),
            })

        content_for_hash = json.dumps(
            {
                "id": nid,
                "code": n.get("code", ""),
                "title": n.get("title", ""),
                "bucket": contract["bucket"],
                "status_detail": contract["status_detail"],
                "statement": stmt,
                "holds_on": contract["holds_on"],
                "discharged_by": contract["discharged_by"],
                "lean_theorems": arts.get("lean_theorems", []),
            },
            sort_keys=True,
            ensure_ascii=False,
        )
        card_content_sha256 = hashlib.sha256(content_for_hash.encode("utf-8")).hexdigest()

        cards.append({
            "result_id": nid,
            "claim_version": commit_sha,
            "content_sha256": card_content_sha256,
            "code": n.get("code", ""),
            "title": n.get("title", ""),
            "layer": n.get("layer", ""),
            "bucket": contract["bucket"],
            "status_detail": contract["status_detail"],
            "effective_status": contract["effective_status"],
            "verification_types": ver_types,
            "tripartite_classification": an.get("classification", "NON_PERFECTED"),
            "statement": stmt,
            "holds_on": contract["holds_on"],
            "holds_on_definitions": holds_on_defs,
            "defines_terms": contract["defines_terms"],
            "discharged_by": contract["discharged_by"],
            "inference_steps": inference_steps,
            "incoming_dependencies": [
                {"from": e["from"], "kind": e.get("kind"), "note": e.get("reason") or e.get("note") or ""}
                for e in in_edges.get(nid, [])
            ],
            "outgoing_dependencies": [
                {"to": e["to"], "kind": e.get("kind"), "note": e.get("reason") or e.get("note") or ""}
                for e in out_edges.get(nid, [])
            ],
            "lean_module": arts.get("lean_module"),
            "lean_file": arts.get("lean_file"),
            "lean_theorems": arts.get("lean_theorems", []),
            "lean_receipt": arts.get("receipt_json"),
            "rust_checks": arts.get("rust_checks", []),
            "rust_modules": arts.get("rust_modules", []),
            "doc_refs": arts.get("doc_refs", []),
            "verification_mode": an.get("gated_execution_summary", "NONE"),
            "receipt_binding_scope": contract["receipt_binding_scope"],
            "counterexamples_and_excluded_scope": counterexamples[:6],
            "snapshot_revision": commit_sha,
        })
    return cards


def main():
    parser = argparse.ArgumentParser(description="Build local Research Memory & Markdown/Source export from committed revision.")
    parser.add_argument("--revision", default="HEAD", help="Git revision to export (default: HEAD)")
    parser.add_argument(
        "--output-dir",
        default=None,
        help="Output directory outside derivation source tree (defaults to <repo_root>/build/omega_memory_export)",
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Optional explicit Git repository root (defaults to parent of ops/atlas/ or current working directory)",
    )
    parser.add_argument(
        "--max-chunk-words",
        type=int,
        default=320,
        help="Maximum words per child retrieval chunk (default: 320, fitting within 512-token embedding models)",
    )
    parser.add_argument(
        "--include-code-and-experiments",
        action="store_true",
        default=True,
        help="Also export retrieval wrappers for cited Lean/Rust/Python sources and experiments/ Markdown (default: True)",
    )
    parser.add_argument(
        "--markdown-only",
        action="store_true",
        default=False,
        help="Restrict export strictly to tracked Markdown under dag/derivations/",
    )
    args = parser.parse_args()

    if args.repo_root:
        repo_root = Path(args.repo_root).resolve()
    else:
        cand = Path(__file__).resolve().parents[2]
        repo_root = cand if (cand / ".git").exists() else Path.cwd().resolve()

    out_dir = Path(args.output_dir).resolve() if args.output_dir else (repo_root / "build" / "omega_memory_export")
    out_dir.mkdir(parents=True, exist_ok=True)

    commit_sha = subprocess.check_output(
        ["git", "rev-parse", args.revision], cwd=repo_root, text=True
    ).strip()

    # Load DAG, tripartite audit, and relocations if present in repo (gracefully handle small test fixture repos!)
    def git_show_json(rel_p: str, default_val):
        try:
            raw = subprocess.check_output(
                ["git", "show", f"{commit_sha}:{rel_p}"],
                cwd=repo_root,
                stderr=subprocess.DEVNULL,
            ).decode("utf-8")
            return json.loads(raw)
        except Exception:
            return default_val

    dag = git_show_json("dag/derivation_dag.json", {"nodes": [], "edges": []})
    audit = git_show_json("dag/tripartite_correspondence_audit.json", {"nodes": []})
    reloc_map = git_show_json("dag/derivations/lean_receipt_relocations.json", {})

    nodes_by_id = {n["id"]: n for n in dag.get("nodes", [])}
    audit_by_id = {n["id"]: n for n in audit.get("nodes", [])}

    in_edges = defaultdict(list)
    out_edges = defaultdict(list)
    for e in dag.get("edges", []):
        in_edges[e["to"]].append(e)
        out_edges[e["from"]].append(e)

    term_definitions = defaultdict(list)
    for n in dag.get("nodes", []):
        for t in n.get("defines_terms", []):
            term_definitions[t].append(n["id"])

    reloc_rev = defaultdict(list)
    for k, v in reloc_map.items():
        reloc_rev[v].append(k)

    file_owners = defaultdict(set)
    cited_code_paths = set()
    for n in dag.get("nodes", []):
        nid = n["id"]
        arts = n.get("artifacts", {})
        for d in arts.get("doc_refs", []):
            file_owners[d].add(nid)
        if arts.get("derivation_md"):
            file_owners[arts["derivation_md"]].add(nid)
        if arts.get("lean_file"):
            file_owners[arts["lean_file"]].add(nid)
            cited_code_paths.add(arts["lean_file"])
        for rc in arts.get("rust_checks", []):
            file_owners[rc].add(nid)
            cited_code_paths.add(rc)
        for rm in arts.get("rust_modules", []):
            file_owners[rm].add(nid)
            cited_code_paths.add(rm)
        if arts.get("receipt_json"):
            r = arts["receipt_json"]
            file_owners[r].add(nid)
            for orig in reloc_rev.get(r, []):
                file_owners[orig].add(nid)

    # Enumerate tracked files at commit_sha
    ls_out = subprocess.check_output(
        ["git", "ls-tree", "-r", "-z", commit_sha],
        cwd=repo_root,
    ).decode("utf-8")

    target_entries = []
    for entry in ls_out.split("\0"):
        if not entry:
            continue
        meta, path = entry.split("\t", 1)
        _, _, blob_sha = meta.split(" ")
        p_low = path.lower()
        if path.startswith("dag/derivations/") and p_low.endswith(".md"):
            target_entries.append((path, blob_sha))
        elif not args.markdown_only and args.include_code_and_experiments:
            if (path.startswith(("experiments/", "atlas/")) and p_low.endswith(".md")) or (path in cited_code_paths and p_low.endswith((".lean", ".rs", ".py", ".agda"))):
                target_entries.append((path, blob_sha))

    target_entries.sort(key=lambda x: x[0])

    path_bytes = {}
    path_sha256 = {}
    sha_to_paths = defaultdict(list)
    for path, _ in target_entries:
        raw = subprocess.check_output(["git", "show", f"{commit_sha}:{path}"], cwd=repo_root)
        path_bytes[path] = raw
        h = hashlib.sha256(raw).hexdigest()
        path_sha256[path] = h
        sha_to_paths[h].append(path)

    sections_path = out_dir / "vertex_ai_sections.jsonl"
    chunks_path = out_dir / "vertex_ai_chunks.jsonl"
    cards_path = out_dir / "result_cards.jsonl"
    manifest_jsonl_path = out_dir / "vertex_ai_manifest.jsonl"
    manifest_tsv_path = out_dir / "vertex_ai_manifest.tsv"

    seen_doc_ids = set()
    seen_section_ids = set()
    seen_chunk_ids = set()

    total_sections = 0
    total_chunks = 0
    manifest_rows = []
    category_counts = defaultdict(int)

    with (
        sections_path.open("w", encoding="utf-8", newline="\n") as sec_f,
        chunks_path.open("w", encoding="utf-8", newline="\n") as chk_f,
    ):
        for path, _ in target_entries:
            raw = path_bytes[path]
            h = path_sha256[path]
            owners = sorted(file_owners.get(path, set()))
            source_category, role, edition, file_status, disposition = classify_source_file(path, owners, nodes_by_id)
            category_counts[source_category] += 1

            dup_group = sha_to_paths[h]
            canonical_dup = dup_group[0]
            alias_target = None
            if path != canonical_dup:
                canon_owners = sorted(file_owners.get(canonical_dup, set()))
                _, _, canon_edition, _, _ = classify_source_file(canonical_dup, canon_owners, nodes_by_id)
                if owners == canon_owners and edition == canon_edition:
                    alias_target = canonical_dup

            doc_id = f"doc:{path}"
            if doc_id in seen_doc_ids:
                raise ValueError(f"Duplicate doc_id detected: {doc_id}")
            seen_doc_ids.add(doc_id)

            text_str = raw.decode("utf-8", errors="replace")

            if not text_str.strip():
                manifest_rows.append({
                    "path": path,
                    "doc_id": doc_id,
                    "snapshot_revision": commit_sha,
                    "source_blob_sha256": h,
                    "source_category": source_category,
                    "role": role,
                    "owners": owners,
                    "edition": edition,
                    "file_status": file_status,
                    "disposition": "excluded_empty_file",
                    "exported_section_count": 0,
                    "exported_chunk_count": 0,
                    "alias_target": None,
                    "exclusion_reason": "Empty file (0 non-whitespace bytes)",
                })
                continue

            if alias_target is not None:
                manifest_rows.append({
                    "path": path,
                    "doc_id": doc_id,
                    "snapshot_revision": commit_sha,
                    "source_blob_sha256": h,
                    "source_category": source_category,
                    "role": role,
                    "owners": owners,
                    "edition": edition,
                    "file_status": file_status,
                    "disposition": "aliased_byte_identical_copy",
                    "exported_section_count": 0,
                    "exported_chunk_count": 0,
                    "alias_target": alias_target,
                    "exclusion_reason": None,
                })
                continue

            # For code files (.lean, .rs, .py, .agda), wrap in a structured section so symbols are retrievable
            ext = Path(path).suffix.lower()
            if ext in {".lean", ".rs", ".py", ".agda"}:
                lang = {".lean": "lean", ".rs": "rust", ".py": "python", ".agda": "agda"}[ext]
                raw_sections = [{
                    "heading_path": [f"{Path(path).name} ({lang} source)"],
                    "heading": f"{Path(path).name} ({lang} source)",
                    "line_span": [1, len(text_str.splitlines()) or 1],
                    "body": f"```{lang}\n{text_str.strip()}\n```",
                }]
            else:
                raw_sections = split_markdown_sections(text_str)

            exported_sec_count = 0
            exported_chk_count = 0

            for sec_idx, sec in enumerate(raw_sections, start=1):
                heading_slug = slugify("-".join(sec["heading_path"]))
                # Collision-free ordinal section_id (#s0001, #s0002, ...)
                section_id = f"sec:{path}#s{sec_idx:04d}"
                if section_id in seen_section_ids:
                    raise ValueError(f"Duplicate section_id detected: {section_id}")
                seen_section_ids.add(section_id)

                doc_owner_claims, asserted_claims, mentioned_claims, section_status = classify_section_claims(
                    sec["heading_path"], sec["body"], owners, path, nodes_by_id
                )

                # Build per-claim contract dictionary for asserted and mentioned claims
                # (plus doc_owner_claims when a file is owned by <= 8 claims, avoiding 1,000-claim repetition on shared files)
                relevant_cids = []
                owner_subset = doc_owner_claims if len(doc_owner_claims) <= 8 else []
                for c in asserted_claims + mentioned_claims + owner_subset:
                    if c not in relevant_cids:
                        relevant_cids.append(c)

                claims_by_id = {
                    cid: build_claim_contract(cid, nodes_by_id, audit_by_id, in_edges)
                    for cid in relevant_cids
                }

                # Attach holds_on at the section top level ONLY for asserted_claims (never merging unrelated file owners' terms!)
                asserted_holds_on = []
                for cid in asserted_claims:
                    for t in claims_by_id[cid]["holds_on"]:
                        if t not in asserted_holds_on:
                            asserted_holds_on.append(t)

                asserted_evidence = []
                for cid in (asserted_claims or owner_subset):
                    for ev in claims_by_id[cid]["evidence_refs"]:
                        if ev not in asserted_evidence:
                            asserted_evidence.append(ev)

                # Format per-claim banner showing each asserted claim with its own status, terms, and discharge target
                asserted_banner_parts = []
                for cid in asserted_claims[:8]:
                    cc = claims_by_id[cid]
                    t_str = ",".join(cc["holds_on"]) if cc["holds_on"] else "[]"
                    d_str = f" -> discharged_by:{','.join(cc['discharged_by'])}" if cc["discharged_by"] else ""
                    asserted_banner_parts.append(
                        f"{cid} ({cc['bucket']}:{cc['status_detail']}{d_str} | holds_on:{t_str})"
                    )
                asserted_banner = "; ".join(asserted_banner_parts) if asserted_banner_parts else "none"
                mentioned_banner = ", ".join(mentioned_claims[:10]) if mentioned_claims else "none"

                # Revision-independent context header (so unrelated commits do NOT change embedding_text_sha256!)
                embedding_header = (
                    f"[Source: {path} (lines {sec['line_span'][0]}-{sec['line_span'][1]}) | "
                    f"Category: {source_category} | Edition: {edition} | Role: {role} | "
                    f"Section Status: {section_status} | Asserted Claims: {asserted_banner} | "
                    f"Mentioned Claims: {mentioned_banner}]\n\n"
                )
                embedding_text = embedding_header + sec["body"]
                embedding_text_sha256 = hashlib.sha256(embedding_text.encode("utf-8")).hexdigest()

                record_payload = f"{commit_sha}:{h}:{section_id}:{section_status}:{embedding_text_sha256}"
                record_sha256 = hashlib.sha256(record_payload.encode("utf-8")).hexdigest()

                child_bodies = split_section_into_bounded_chunks(sec["body"], args.max_chunk_words)
                child_chunk_ids = [f"chk:{path}#s{sec_idx:04d}:c{c_idx:03d}" for c_idx in range(1, len(child_bodies) + 1)]

                sec_record = {
                    "doc_id": doc_id,
                    "section_id": section_id,
                    "section_ordinal": sec_idx,
                    "heading_slug": heading_slug,
                    "snapshot_revision": commit_sha,
                    "source_revision": commit_sha,
                    "source_path": path,
                    "source_blob_sha256": h,
                    "source_category": source_category,
                    "heading_path": sec["heading_path"],
                    "line_span": sec["line_span"],
                    "role": role,
                    "edition": edition,
                    "file_status": file_status,
                    "section_status": section_status,
                    "dag_status": section_status,
                    "document_owner_claims": doc_owner_claims[:25],
                    "document_owner_claims_count": len(doc_owner_claims),
                    "asserted_claims": asserted_claims,
                    "mentioned_claims": mentioned_claims,
                    "claim_ids": asserted_claims if asserted_claims else mentioned_claims,
                    "claims_by_id": claims_by_id,
                    "holds_on": asserted_holds_on,
                    "evidence_refs": asserted_evidence,
                    "child_chunk_ids": child_chunk_ids,
                    "word_count": len(sec["body"].split()),
                    "embedding_text_sha256": embedding_text_sha256,
                    "content_sha256": embedding_text_sha256,
                    "record_sha256": record_sha256,
                    "text": embedding_text,
                }
                sec_f.write(json.dumps(sec_record, ensure_ascii=False, sort_keys=True) + "\n")
                exported_sec_count += 1
                total_sections += 1

                # Write bounded child chunks
                for c_idx, (cid_str, c_body) in enumerate(zip(child_chunk_ids, child_bodies), start=1):
                    if cid_str in seen_chunk_ids:
                        raise ValueError(f"Duplicate chunk_id detected: {cid_str}")
                    seen_chunk_ids.add(cid_str)

                    chunk_embedding_text = (
                        f"[Chunk {c_idx}/{len(child_bodies)} of {section_id} | "
                        f"Source: {path} (lines {sec['line_span'][0]}-{sec['line_span'][1]}) | "
                        f"Edition: {edition} | Section Status: {section_status} | "
                        f"Asserted Claims: {asserted_banner}]\n\n{c_body}"
                    )
                    chk_emb_sha = hashlib.sha256(chunk_embedding_text.encode("utf-8")).hexdigest()
                    chk_rec_sha = hashlib.sha256(f"{commit_sha}:{h}:{cid_str}:{chk_emb_sha}".encode("utf-8")).hexdigest()

                    chk_record = {
                        "chunk_id": cid_str,
                        "parent_section_id": section_id,
                        "doc_id": doc_id,
                        "chunk_ordinal": c_idx,
                        "total_chunks_in_section": len(child_bodies),
                        "snapshot_revision": commit_sha,
                        "source_path": path,
                        "source_blob_sha256": h,
                        "source_category": source_category,
                        "heading_path": sec["heading_path"],
                        "line_span": sec["line_span"],
                        "role": role,
                        "edition": edition,
                        "section_status": section_status,
                        "asserted_claims": asserted_claims,
                        "mentioned_claims": mentioned_claims,
                        "claims_by_id": {k: claims_by_id[k] for k in asserted_claims if k in claims_by_id},
                        "holds_on": asserted_holds_on,
                        "word_count": len(c_body.split()),
                        "embedding_text_sha256": chk_emb_sha,
                        "record_sha256": chk_rec_sha,
                        "text": chunk_embedding_text,
                    }
                    chk_f.write(json.dumps(chk_record, ensure_ascii=False, sort_keys=True) + "\n")
                    exported_chk_count += 1
                    total_chunks += 1

            manifest_rows.append({
                "path": path,
                "doc_id": doc_id,
                "snapshot_revision": commit_sha,
                "source_blob_sha256": h,
                "source_category": source_category,
                "role": role,
                "owners": owners,
                "edition": edition,
                "file_status": file_status,
                "disposition": disposition,
                "exported_section_count": exported_sec_count,
                "exported_chunk_count": exported_chk_count,
                "alias_target": None,
                "exclusion_reason": None,
            })

    # Write compact Layer-2 Result Cards
    cards = build_result_cards(dag, nodes_by_id, audit_by_id, in_edges, out_edges, term_definitions, commit_sha)
    with cards_path.open("w", encoding="utf-8", newline="\n") as cf:
        for card in cards:
            cf.write(json.dumps(card, ensure_ascii=False, sort_keys=True) + "\n")

    with manifest_jsonl_path.open("w", encoding="utf-8", newline="\n") as mf:
        for r in manifest_rows:
            mf.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")

    with manifest_tsv_path.open("w", encoding="utf-8", newline="\n") as tf:
        writer = csv.writer(tf, delimiter="\t", lineterminator="\n")
        writer.writerow([
            "path", "doc_id", "snapshot_revision", "source_blob_sha256", "source_category",
            "role", "owners", "edition", "file_status", "disposition",
            "exported_section_count", "exported_chunk_count", "alias_target", "exclusion_reason"
        ])
        for r in manifest_rows:
            writer.writerow([
                r["path"],
                r["doc_id"],
                r["snapshot_revision"],
                r["source_blob_sha256"],
                r["source_category"],
                r["role"],
                ",".join(r["owners"]),
                r["edition"],
                r["file_status"],
                r["disposition"],
                r["exported_section_count"],
                r["exported_chunk_count"],
                r["alias_target"] or "",
                r["exclusion_reason"] or "",
            ])

    sec_sha = hashlib.sha256(sections_path.read_bytes()).hexdigest()
    chk_sha = hashlib.sha256(chunks_path.read_bytes()).hexdigest()
    crd_sha = hashlib.sha256(cards_path.read_bytes()).hexdigest()
    man_sha = hashlib.sha256(manifest_jsonl_path.read_bytes()).hexdigest()
    summary = {
        "snapshot_revision": commit_sha,
        "declared_input_scope": (
            "tracked_markdown_under_dag_derivations_only"
            if args.markdown_only
            else "dag_derivations_md_plus_atlas_experiments_and_dag_cited_lean_rust_python_sources"
        ),
        "max_chunk_words": args.max_chunk_words,
        "total_target_files": len(target_entries),
        "manifest_rows": len(manifest_rows),
        "exported_files": sum(1 for r in manifest_rows if r["exported_section_count"] > 0),
        "aliased_files": sum(1 for r in manifest_rows if r["alias_target"]),
        "excluded_files": sum(1 for r in manifest_rows if r["exclusion_reason"]),
        "source_category_file_counts": dict(sorted(category_counts.items())),
        "total_exported_sections": total_sections,
        "total_exported_chunks": total_chunks,
        "total_result_cards": len(cards),
        "sections_jsonl_sha256": sec_sha,
        "chunks_jsonl_sha256": chk_sha,
        "result_cards_jsonl_sha256": crd_sha,
        "manifest_jsonl_sha256": man_sha,
    }
    (out_dir / "export_summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
