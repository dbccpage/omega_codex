#!/usr/bin/env python3
"""Repeatable local Research Memory & Markdown/Source Exporter for Omega Codex.

Implements the strict evidence-state and section-classification contracts:
1. Unified Evidence-State Resolver (`resolve_evidence_state`):
   - Separates registered paths from verified receipts and replays:
     - `prose_referenced`: tracked doc_refs exist in the Git snapshot.
     - `lean_source_present`: `lean_file` exists in the Git snapshot.
     - `lean_receipt_verified`: `receipt_json` (or relocated target) exists in the Git snapshot
       and the verified receipt binds the source and its recorded imports at that revision.
     - `rust_check_registered`: `rust_checks` path(s) exist in the Git snapshot.
     - `rust_execution_recorded`: gated receipt exists in the Git snapshot (`status: MUTATION_EXECUTION_VERIFIED` or `EXECUTION_RECORDED` or Python historical receipt).
     - `rust_current_receipt`: gated receipt bindings match current inputs (`gated_execution_summary` in `{"VERIFIED", "INDEPENDENTLY_REPLAYED"}`).
     - `rust_independently_replayed`: gated receipt has verified independent replay in the per-check audit rows for those same inputs.
     - `automated_tripartite_classification`: preserved in its own field (`PERFECTED`, `CONDITIONALLY_PERFECTED`, `NON_PERFECTED`), NEVER conflated with `human_reviewed`.
     - `human_reviewed`: attached ONLY when an explicit `human_review_record` (with `reviewer`, `reviewed_version`, `scope`, and `review_record`) is present on the node.
2. Modeling separation of derivation vs. discharge vs. motivation:
   - `inference_steps` records structural/proposed grouping provenance (`grouping_origin: "declared_derivation"` vs `"structural_dag_inferred"`), and assigns `verification_type = "formally_checked"` to a discharge step ONLY when the discharging node itself has `lean_receipt_verified == True`.
   - `motivates_bridge` edges are stored in `motivation_links` (never conflated with deductive `inference_steps`).
3. Conservative `classify_section_claims`:
   - Never promotes a negated or comparative heading (e.g., `"OWE-02 remains open; DER-01 does not discharge it"`) or a filename fallback (`der_01.md`) over an explicitly open subsection heading (`"Open question"`).
4. Line- and indentation-preserving bounded chunk splitter (`split_section_into_bounded_chunks`):
   - Splits oversized code blocks and prose sections on line boundaries (never flattening lines with `" ".join(words)`), re-wrapping split fenced code continuations with proper opening/closing fences and `continuation_of_chunk` metadata, and enforcing `--max-chunk-words` across the full chunk (including context header).
"""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from collections import defaultdict
from contextlib import contextmanager
from functools import cache
from pathlib import Path


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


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


def resolve_evidence_state(
    nid: str,
    nodes_by_id: dict,
    audit_by_id: dict,
    in_edges: dict,
    tracked_set: set,
    reloc_map: dict,
    git_json_loader,
    source_digest,
) -> dict:
    """Single source of truth for evidence state and permitted verification labels across
    exporter, result cards, inference steps, and packet warnings.
    """
    n = nodes_by_id.get(nid, {})
    an = audit_by_id.get(nid, {})
    arts = n.get("artifacts", {})
    af = an.get("facets", {})
    lean_af = af.get("lean_4", {})

    doc_refs = [d for d in arts.get("doc_refs", []) if d in tracked_set]
    prose_referenced = len(doc_refs) > 0

    lean_file = arts.get("lean_file")
    lean_source_present = bool(lean_file and lean_file in tracked_set)

    raw_rec = arts.get("receipt_json")
    actual_rec = reloc_map.get(raw_rec, raw_rec) if raw_rec else None
    lean_receipt_present = bool(actual_rec and actual_rec in tracked_set)

    def matches(path, expected):
        path = reloc_map.get(path, path)
        return isinstance(expected, str) and path in tracked_set and source_digest(path) == expected

    lean_receipt_verified = False
    if lean_source_present and lean_receipt_present:
        record = git_json_loader(actual_rec) or {}
        imports = record.get("import_closure", record.get("direct_imports", {}))
        lean_receipt_verified = (
            record.get("verified") is True
            and record.get("source") == lean_file
            and matches(lean_file, record.get("source_sha256"))
            and isinstance(imports, dict)
            and all(matches(path, expected) for path, expected in imports.items())
            and (not lean_af or (lean_af.get("receipt_verified") is True and lean_af.get("zero_sorry") is True))
        )

    registered_rust_paths = arts.get("rust_checks", [])
    existing_rust_checks = [r for r in registered_rust_paths if r in tracked_set]
    rust_check_registered = len(existing_rust_checks) > 0

    # Gated execution receipt inspection (from facets.mechanization or top-level audit fields, plus live current/v2/ receipts)
    mech_af = af.get("mechanization", {})
    gated_summary = mech_af.get("gated_execution_status") or an.get("gated_execution_summary", "NONE")
    gated_checks = mech_af.get("gated_checks") or an.get("gated_checks", [])
    gated_receipts = [g.get("receipt") for g in gated_checks if g.get("receipt") and g.get("receipt") in tracked_set]

    # The Rust audit checks the suite's expected input set, run counts and command.
    # Bind its positive rows to this Git snapshot before exporting a current label.
    rust_execution_recorded = bool(gated_receipts)
    rust_current_receipt = False
    rust_independently_replayed = False
    if gated_summary in {"VERIFIED", "INDEPENDENTLY_REPLAYED"} and gated_checks:
        current = []
        replayed = []
        for row in gated_checks:
            path, check = row.get("receipt"), row.get("check")
            record = (git_json_loader(path) or {}) if path in tracked_set else {}
            bindings = record.get("bound_sha256", {})
            recorded_check = record.get("check")
            valid = (
                row.get("status") == "MUTATION_EXECUTION_VERIFIED"
                and row.get("commit_binding") == "MATCH"
                and check in existing_rust_checks
                and isinstance(recorded_check, str)
                and isinstance(bindings, dict)
                and recorded_check in bindings
                and nid in record.get("nodes", [])
                and record.get("schema") == "omega_codex.gated_execution_receipt/2"
                and record.get("result") == "PASS"
                and record.get("exit_code") == 0 and record.get("tests_run", 0) > 0
                and all(record.get(key) == 0 for key in ("errors", "failures", "skipped"))
                and all(matches(check if p == recorded_check else p, h) for p, h in bindings.items())
            )
            current.append(valid)
            replayed.append(valid and row.get("attestation") == "INDEPENDENTLY_REPLAYED"
                            and row.get("independent_replay", {}).get("agrees") is True)
        rust_current_receipt = all(current)
        rust_independently_replayed = all(replayed)
        gated_summary = ("INDEPENDENTLY_REPLAYED" if rust_independently_replayed else
                         "VERIFIED" if rust_current_receipt else "UNVERIFIED")

    # Human review requires an explicit human_review_record object with reviewer, reviewed_version, scope, review_record
    hr = n.get("human_review_record")
    human_reviewed = bool(
        isinstance(hr, dict)
        and hr.get("reviewer")
        and hr.get("reviewed_version")
        and hr.get("scope")
        and hr.get("review_record")
    )

    # Permitted verification_types list (never claiming numerically_tested without a recorded execution receipt,
    # never claiming formally_checked without a verified Lean receipt, and never claiming human_reviewed from automated audit)
    ver_types = []
    if prose_referenced:
        ver_types.append("reported_by_source")
    if lean_receipt_verified:
        ver_types.append("formally_checked")
    if rust_check_registered:
        ver_types.append("rust_check_registered")
    if rust_execution_recorded:
        ver_types.append("execution_recorded")
    if rust_current_receipt:
        ver_types.append("numerically_tested")
    if rust_independently_replayed:
        ver_types.append("independently_replayed")
    if human_reviewed:
        ver_types.append("human_reviewed")

    receipt_scope = (
        "TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY"
        if gated_receipts
        else ("CHECK_REGISTERED_NO_EXECUTION_RECEIPT" if rust_check_registered else "LEAN_OR_PROSE_ONLY")
    )

    return {
        "prose_referenced": prose_referenced,
        "existing_doc_refs": doc_refs,
        "lean_source_present": lean_source_present,
        "lean_file": lean_file if lean_source_present else None,
        "lean_receipt_present": lean_receipt_present,
        "lean_receipt": actual_rec if lean_receipt_present else None,
        "lean_receipt_verified": lean_receipt_verified,
        "registered_rust_paths": registered_rust_paths,
        "existing_rust_checks": existing_rust_checks,
        "missing_registered_rust_paths": [r for r in registered_rust_paths if r not in tracked_set],
        "rust_check_registered": rust_check_registered,
        "gated_receipts": gated_receipts,
        "gated_execution_summary": gated_summary,
        "rust_execution_recorded": rust_execution_recorded,
        "rust_current_receipt": rust_current_receipt,
        "rust_independently_replayed": rust_independently_replayed,
        "automated_tripartite_classification": an.get("classification", "UNCLASSIFIED"),
        "human_reviewed": human_reviewed,
        "human_review_record": hr if human_reviewed else None,
        "verification_types": ver_types,
        "receipt_binding_scope": receipt_scope,
    }


def classify_source_file(rel_path: str, owners: list[str], nodes_by_id: dict) -> tuple[str, str, str, str, str]:
    """Return (source_category, role, edition, file_status, disposition)."""
    p = Path(rel_path)
    ext = p.suffix.lower()
    parts = rel_path.split("/")
    top = parts[2] if (rel_path.startswith("dag/derivations/") and len(parts) > 3) else (parts[0] if parts else "<root>")
    name_low = p.name.lower()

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
    elif owners and all(
        "recovered_claim_intake_2026_11_16" in nodes_by_id.get(owner, {}).get("holds_on", [])
        or nodes_by_id.get(owner, {}).get("status_detail") in {"ARCHIVED_UNREPLAYED_PAPER", "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"}
        for owner in owners
    ):
        edition = "historical_intake"
        source_category = "historical_and_superseded"
    else:
        edition = "active_codex"
        source_category = "current_derivations"

    if name_low == "claim_ledger.md":
        role = "generated_index"
    elif ext in {".lean", ".agda"}:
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

        m_fence = fence_open_re.match(line)
        if m_fence:
            run, tail = m_fence.group(1), m_fence.group(2)
            ch = run[0]
            rlen = len(run)
            if not in_fence:
                if not (ch == "`" and "`" in tail):
                    in_fence = True
                    fence_char = ch
                    fence_len = rlen
                    cur_lines.append(line)
                    continue
            else:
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


def split_section_into_bounded_chunks(
    body: str,
    sec_line_start: int,
    max_body_words: int,
) -> list[dict]:
    """Split a section body into retrieval chunks of at most `max_body_words` words
    while preserving EVERY line break, indentation, and fenced code block intact.
    Never flattens lines with `" ".join(words)`.
    Returns a list of dicts:
      {
        "body": str,
        "line_span": [start_line, end_line],
        "is_continuation": bool,
      }
    """
    max_body_words = max(20, max_body_words)
    lines = body.splitlines()
    if not lines:
        return [{"body": "", "line_span": [sec_line_start, sec_line_start], "is_continuation": False}]

    total_words = sum(len(ln.split()) for ln in lines)
    if total_words <= max_body_words:
        return [{
            "body": body,
            "line_span": [sec_line_start, sec_line_start + len(lines) - 1],
            "is_continuation": False,
        }]

    fence_open_re = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

    chunks = []
    cur_lines = []
    cur_words = 0
    cur_start_idx = 0

    in_fence = False
    fence_char = ""
    fence_len = 0
    fence_open_line = ""

    def flush_chunk(end_idx: int, reopen_fence: bool):
        nonlocal cur_lines, cur_words, cur_start_idx
        if not cur_lines:
            return
        out_lines = list(cur_lines)
        if reopen_fence and in_fence:
            # Close the active fence cleanly at the end of this chunk
            out_lines.append(fence_char * fence_len)
        chunks.append({
            "body": "\n".join(out_lines),
            "line_span": [sec_line_start + cur_start_idx, sec_line_start + end_idx],
            "is_continuation": len(chunks) > 0,
        })
        cur_lines = []
        cur_words = 0
        cur_start_idx = end_idx + 1
        if reopen_fence and in_fence:
            # Re-open the same fence with its info string at the start of the continuation chunk
            cur_lines.append(fence_open_line)
            cur_words += len(fence_open_line.split())

    for idx, line in enumerate(lines):
        lw = len(line.split())
        # Reserve 2 words if we are inside a fence and might need to append a closing fence line
        fence_allowance = 2 if in_fence else 0

        if cur_lines and (cur_words + lw + fence_allowance > max_body_words):
            # Flush current lines before adding this line (preserving line & indentation structure!)
            flush_chunk(idx - 1, reopen_fence=True)

        # If a single long prose line still exceeds max_body_words, split that line on max_body_words while preserving its leading indent
        if lw > max_body_words and not in_fence:
            indent_match = re.match(r"^(\s*)", line)
            indent = indent_match.group(1) if indent_match else ""
            lwords = line.split()
            for w_i in range(0, len(lwords), max_body_words):
                seg = indent + " ".join(lwords[w_i : w_i + max_body_words])
                chunks.append({
                    "body": seg,
                    "line_span": [sec_line_start + idx, sec_line_start + idx],
                    "is_continuation": len(chunks) > 0,
                })
            cur_start_idx = idx + 1
            continue

        cur_lines.append(line)
        cur_words += lw

        # Update fence state AFTER appending the line
        m_fence = fence_open_re.match(line)
        if m_fence:
            run, tail = m_fence.group(1), m_fence.group(2)
            ch, rlen = run[0], len(run)
            if not in_fence:
                if not (ch == "`" and "`" in tail):
                    in_fence = True
                    fence_char = ch
                    fence_len = rlen
                    fence_open_line = line
            else:
                if ch == fence_char and rlen >= fence_len and tail.strip() == "":
                    in_fence = False
                    fence_char = ""
                    fence_len = 0
                    fence_open_line = ""

    if cur_lines:
        flush_chunk(len(lines) - 1, reopen_fence=False)

    return chunks if chunks else [{"body": body, "line_span": [sec_line_start, sec_line_start + len(lines) - 1], "is_continuation": False}]


def normalize_claim_token(prefix: str, num: str) -> str:
    prefix = prefix.upper()
    if prefix in {"DER", "OWE", "IMG"} and len(num) == 1:
        return f"{prefix}-0{num}"
    if prefix in {"DER", "OWE", "IMG"} and len(num) == 2 and num.startswith("0"):
        return f"{prefix}-{num}"
    return f"{prefix}-{int(num):02d}" if (prefix in {"DER", "OWE", "IMG"} and len(num) <= 2) else f"{prefix}-{num}"


OPEN_OR_UNRESOLVED_HEADING_RE = re.compile(
    r"\b(open\s+question|open\s+problem|open\s+obligation|unresolved|future\s+work|what\s+remains\s+open|remaining\s+gap|unverified|conjecture|owed\s+bridge)\b",
    re.IGNORECASE,
)
COMPARATIVE_OR_CITATION_HEADING_RE = re.compile(
    r"\b(vs\.?|versus|compare|comparison|compared\s+with|citing|citation|relation\s+to|from\s+der-|from\s+owe-|does\s+not\s+discharge|not\s+discharged)\b",
    re.IGNORECASE,
)
NEGATED_CLAIM_CONTEXT_RE = re.compile(
    r"\b(does\s+not\s+discharge|not\s+discharge|cannot\s+discharge|fails\s+to\s+discharge|does\s+not\s+prove|does\s+not\s+establish|not\s+established\s+by|neither\s+derived\s+nor)\b",
    re.IGNORECASE,
)


CARD_FIELDS = (
    "Statement", "Holds On (Terms)", "Discharges / Extends",
    "Counterexamples / Excluded Scope", "Lean / Rust / Receipt Pointers",
)
CARD_HEADING = re.compile(r"^(DER|OWE|IMG|TFQ)-(\d+):\s+\S", re.IGNORECASE)
CARD_FIELD = re.compile(r"^\s*(?:[-*]\s+)?\*\*([^*]+?)\*\*\s*:?\s+(.+)$")
WITNESS_LINE = re.compile(r"^(countermodel|obstructs):\s+(.+)$", re.IGNORECASE)


def canonical_claim(heading_path: list[str]) -> str | None:
    match = CARD_HEADING.match(heading_path[-1]) if heading_path else None
    return normalize_claim_token(*match.groups()) if match else None


def card_fields(section: dict) -> list[str]:
    """Read the five leading fields of a claim section in source order."""
    fields = []
    for line in section["body"].splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        match = CARD_FIELD.match(line)
        if not match:
            break
        fields.append(match[1].rstrip(":"))
    return fields


def dag_source_lines(raw: bytes):
    """Locate actual top-level node fields in the committed JSON, including reordered fields."""
    text = raw.decode("utf-8-sig")
    decoder = json.JSONDecoder()
    whitespace = re.compile(r"\s*")

    def advance(offset):
        return whitespace.match(text, offset).end()

    def fields(start):
        offset = advance(start + 1)
        while text[offset] != "}":
            key, end = decoder.raw_decode(text, offset)
            value = advance(advance(end) + 1)  # colon
            yield key, value
            _, end = decoder.raw_decode(text, value)
            offset = advance(end)
            if text[offset] == ",":
                offset = advance(offset + 1)

    array = next(value for key, value in fields(advance(0)) if key == "nodes")
    offset = advance(array + 1)
    line, previous = 1, 0
    while text[offset] != "]":
        node, end = decoder.raw_decode(text, offset)
        wanted = "statement" if isinstance(node.get("statement"), str) and node["statement"] else "id"
        position = next(value for key, value in fields(offset) if key == wanted)
        line += text.count("\n", previous, position)
        yield node["id"], "dag_" + wanted, line
        previous = position
        offset = advance(end)
        if text[offset] == ",":
            offset = advance(offset + 1)


def add_source_pointer(spans: dict, claim_id: str, rank: tuple, pointer: dict) -> None:
    candidates = sorted([*spans[claim_id], (rank, pointer)], key=lambda item: item[0])
    distinct = {}
    for entry in candidates:
        distinct.setdefault(entry[1]["source_path"], entry)
    spans[claim_id] = list(distinct.values())[:2]


def section_witnesses(section: dict, path: str, digest: str, source_lines: list[str]) -> list[dict]:
    """Read explicit witness lines from prose, keeping their exact Git locations."""
    records = []
    fence = None
    in_math = False
    start, end = section["line_span"]
    for number, line in enumerate(source_lines[start - 1:end], start):
        stripped = line.strip()
        marker = re.match(r"^(\x60{3,}|~{3,})", stripped)
        if marker:
            run = marker[1]
            if fence is None:
                fence = run
            elif run[0] == fence[0] and len(run) >= len(fence) and not stripped[len(run):].strip():
                fence = None
            continue
        if not fence and stripped.startswith("$$"):
            if stripped == "$$" or stripped.count("$$") == 1:
                in_math = not in_math
            continue
        if fence or in_math or line.startswith(("    ", "\t")) or stripped.startswith(">"):
            continue
        field = CARD_FIELD.match(stripped)
        if field:
            if field[1].rstrip(":") != "Counterexamples / Excluded Scope":
                continue
            stripped = field[2]
        elif stripped.startswith(("- ", "* ")):
            stripped = stripped[2:]
        for part in re.split(r"(?<=[.!?])\s+(?=(?:countermodel|obstructs):)", stripped, flags=re.IGNORECASE):
            witness = WITNESS_LINE.match(part)
            if witness:
                records.append({"kind": witness[1].lower(), "text": witness[2], "source_path": path,
                                "line_span": [number, number], "source_blob_sha256": digest})
    return records


def classify_section_claims(
    heading_path: list[str],
    body: str,
    doc_owners: list[str],
    rel_path: str,
    nodes_by_id: dict,
) -> tuple[list[str], list[str], list[str], str]:
    """Conservative section-claim classifier (Review Finding #4):
    Separates:
    - document_owner_claims: claims that own or describe the document in the DAG
    - asserted_claims: claims explicitly declared as the subject of this section
    - mentioned_claims: claims referenced, compared, or negated in the section
    - section_status: derived strictly from asserted_claims (or conservative UNSCOPED/OPEN/MIXED)
    """
    claim_re = re.compile(r"\b(DER|OWE|TFQ|IMG)[-_]([0-9]{1,5})\b", re.IGNORECASE)

    immediate_heading = heading_path[-1] if heading_path else ""
    heading_is_open_topic = bool(OPEN_OR_UNRESOLVED_HEADING_RE.search(immediate_heading))
    heading_is_comparative = bool(COMPARATIVE_OR_CITATION_HEADING_RE.search(immediate_heading))

    # Extract claims in immediate heading
    imm_heading_claims = []
    for m in claim_re.finditer(immediate_heading):
        cid = normalize_claim_token(m.group(1), m.group(2))
        if cid not in imm_heading_claims:
            imm_heading_claims.append(cid)

    # Extract claims in ancestor headings (only usable if immediate heading is NOT an open/unresolved or comparative heading)
    ancestor_heading_claims = []
    if not imm_heading_claims and not heading_is_open_topic and not heading_is_comparative and len(heading_path) > 1:
        for h in reversed(heading_path[:-1]):
            if OPEN_OR_UNRESOLVED_HEADING_RE.search(h) or COMPARATIVE_OR_CITATION_HEADING_RE.search(h):
                break
            for m in claim_re.finditer(h):
                cid = normalize_claim_token(m.group(1), m.group(2))
                if cid not in ancestor_heading_claims:
                    ancestor_heading_claims.append(cid)
            if ancestor_heading_claims:
                break

    # Extract claims in body, checking each sentence/clause for negated context around a claim ID
    body_claims = []
    positively_asserted_in_body = []
    negated_or_contrasted_in_body = set()

    for sent in re.split(r"(?<=[.!?;])\s+|\n+", body):
        sent_cids = []
        for m in claim_re.finditer(sent):
            cid = normalize_claim_token(m.group(1), m.group(2))
            if cid not in body_claims:
                body_claims.append(cid)
            if cid not in sent_cids:
                sent_cids.append(cid)
        if not sent_cids:
            continue
        # If sentence has negation/limitation phrasing ("OWE-02 remains open; DER-01 does not discharge it"),
        # any claim in the negated clause is marked negated/contrasted rather than asserted!
        for clause in re.split(r"[;,]|\bwhile\b|\bwhereas\b|\bbut\b", sent, flags=re.IGNORECASE):
            clause_cids = [
                normalize_claim_token(m.group(1), m.group(2))
                for m in claim_re.finditer(clause)
            ]
            if not clause_cids:
                continue
            if NEGATED_CLAIM_CONTEXT_RE.search(clause):
                for c in clause_cids:
                    negated_or_contrasted_in_body.add(c)
            else:
                for c in clause_cids:
                    if c not in positively_asserted_in_body:
                        positively_asserted_in_body.append(c)

    # Filename claim candidate
    file_claim = None
    m_file = re.match(r"^(der|owe|tfq|img)[-_]([0-9]+)", Path(rel_path).name.lower())
    if m_file:
        file_claim = normalize_claim_token(m_file.group(1), m_file.group(2))

    # Determine asserted_claims conservatively:
    subject = canonical_claim(heading_path)
    if subject in nodes_by_id and tuple(card_fields({"body": body})) == CARD_FIELDS:
        asserted = [subject]
    elif heading_is_comparative:
        # Comparative heading ("DER-01 vs DER-02" or "Citing DER-01"): treat all as mentioned, none as single asserted claim
        asserted = []
    elif imm_heading_claims:
        # Filter out any claim that is negated in the heading itself
        if NEGATED_CLAIM_CONTEXT_RE.search(immediate_heading):
            asserted = []
        else:
            asserted = list(imm_heading_claims)
    elif heading_is_open_topic:
        # Heading explicitly says "Open question" / "Unresolved extension":
        # NEVER fall back to a DER-* filename or DER-* parent heading!
        # Only assert an OWED claim if there is a single unambiguous OWED claim in the body.
        owed_in_body = [
            c for c in body_claims
            if c not in negated_or_contrasted_in_body
            and (c.startswith("OWE-") or nodes_by_id.get(c, {}).get("bucket") == "OWED")
        ]
        if len(owed_in_body) == 1:
            asserted = list(owed_in_body)
        else:
            asserted = []
    elif ancestor_heading_claims:
        # Only inherit ancestor heading claim if body doesn't introduce conflicting/open claims
        non_neg_body = [c for c in body_claims if c not in negated_or_contrasted_in_body]
        if not non_neg_body or set(non_neg_body).issubset(set(ancestor_heading_claims)):
            asserted = list(ancestor_heading_claims)
        else:
            asserted = []
    else:
        # No heading claims and not an explicit open/comparative heading:
        # Allow filename or single-owner fallback ONLY when:
        # 1. The document has <= 1 owner (or file_claim is the sole non-negated claim in body), AND
        # 2. The body does NOT mix multiple claims or negate the file_claim.
        non_neg_body = [c for c in body_claims if c not in negated_or_contrasted_in_body]
        if file_claim and file_claim not in negated_or_contrasted_in_body:
            other_claims = [c for c in body_claims if c != file_claim]
            if not other_claims and len(doc_owners) <= 1:
                asserted = [file_claim]
            else:
                asserted = []
        elif len(doc_owners) == 1 and doc_owners[0] not in negated_or_contrasted_in_body and len(body_claims) <= 1:
            if not body_claims or body_claims[0] == doc_owners[0]:
                asserted = list(doc_owners)
            else:
                asserted = []
        else:
            asserted = []

    asserted_set = set(asserted)
    mentioned = []
    for c in imm_heading_claims + ancestor_heading_claims + body_claims:
        if c not in asserted_set and c not in mentioned:
            mentioned.append(c)

    # Derive section_status strictly from asserted_claims
    if asserted:
        statuses = []
        for cid in asserted:
            n = nodes_by_id.get(cid)
            if n:
                sd = n.get("status_detail", "")
                b = n.get("bucket", "")
                if sd in {
                    "DERIVED_CONDITIONALLY",
                    "DISCHARGED_PROOF_OBLIGATION",
                    "OPEN_PROOF_OBLIGATION",
                    "PRICED_PROOF_OBLIGATION",
                    "SUPPLIED_HOST_TERMS",
                    "UNFREEZING_CHOICE",
                    "ARCHIVED_UNREPLAYED_PAPER",
                    "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW",
                }:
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
    elif heading_is_open_topic:
        section_status = "OPEN_PROOF_OBLIGATION"
    elif len(mentioned) > 1:
        section_status = "MIXED_SECTION_CLAIMS"
    else:
        section_status = "UNSCOPED_SECTION"

    return sorted(doc_owners), asserted, mentioned, section_status

def build_claim_contract(
    cid: str,
    nodes_by_id: dict,
    audit_by_id: dict,
    in_edges: dict,
    evidence_state_by_id: dict | None = None,
) -> dict:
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
            "evidence_state": {},
            "verification_types": [],
            "receipt_binding_scope": "NONE",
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
    for rc in arts.get("rust_checks", []):
        if rc not in ev:
            ev.append(rc)
    for g in an.get("gated_checks", []):
        if g.get("receipt") and g["receipt"] not in ev:
            ev.append(g["receipt"])

    ev_state = (evidence_state_by_id or {}).get(cid, {})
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
        "evidence_state": ev_state,
        "verification_types": ev_state.get("verification_types", []),
        "receipt_binding_scope": ev_state.get(
            "receipt_binding_scope",
            "TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY"
            if an.get("gated_checks")
            else ("CHECK_REGISTERED_NO_EXECUTION_RECEIPT" if arts.get("rust_checks") else "LEAN_OR_PROSE_ONLY"),
        ),
    }


def build_result_cards(
    dag: dict,
    nodes_by_id: dict,
    audit_by_id: dict,
    in_edges: dict,
    out_edges: dict,
    term_definitions: dict,
    evidence_state_by_id: dict,
    commit_sha: str,
    source_spans: dict | None = None,
    witnesses: dict | None = None,
) -> list[dict]:
    """Build compact Layer-2 Result Cards for every DAG node using the unified evidence_state."""
    cards = []
    for n in dag["nodes"]:
        nid = n["id"]
        contract = build_claim_contract(nid, nodes_by_id, audit_by_id, in_edges, evidence_state_by_id)
        an = audit_by_id.get(nid, {})
        arts = n.get("artifacts", {})
        ev_state = evidence_state_by_id[nid]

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
            if any(
                k in sent.lower()
                for k in (
                    "countermodel",
                    "counterexample",
                    "refut",
                    "fails",
                    "cannot",
                    "no ",
                    "obstruct",
                    "near variant",
                    "ablation",
                    "open",
                    "conditional",
                )
            ):
                counterexamples.append(sent.strip())

        recorded_witnesses = (witnesses or {}).get(nid, [])
        explicit = [f"{w['kind']}: {w['text']}" for w in recorded_witnesses]
        statement_witnesses = [sentence for sentence in counterexamples if WITNESS_LINE.match(sentence)]
        excluded_scope = list(dict.fromkeys([*explicit, *statement_witnesses, *counterexamples[:6]]))
        pointers = (source_spans or {}).get(nid, [])

        # Verification types come strictly from resolve_evidence_state
        # (plus discharge propagation ONLY when the discharging node itself has verified Lean or current Rust receipt)
        ver_types = list(ev_state["verification_types"])
        if contract["discharged_by"]:
            if "formally_checked" not in ver_types and any(
                evidence_state_by_id.get(d, {}).get("lean_receipt_verified") for d in contract["discharged_by"]
            ):
                ver_types.append("formally_checked")
            if "numerically_tested" not in ver_types and any(
                evidence_state_by_id.get(d, {}).get("rust_current_receipt") for d in contract["discharged_by"]
            ):
                ver_types.append("numerically_tested")

        # Grouped Inference Steps:
        # 1. Deductive / term-supplying premises (derives, supplies_terms)
        inc_list = in_edges.get(nid, [])
        joint_derivation_premises = [
            {
                "premise_id": e["from"],
                "premise_version": commit_sha,
                "edge_kind": e.get("kind"),
                "is_jointly_required": True,
                "note": e.get("reason") or e.get("note") or "",
            }
            for e in inc_list
            if e.get("kind") in {"derives", "supplies_terms"}
        ]
        inference_steps = []
        if joint_derivation_premises or contract["bucket"] == "DERIVED":
            if ev_state["lean_receipt_verified"]:
                primary_method = "lean4_constructive_derivation"
                primary_vtype = "formally_checked"
            elif ev_state["rust_current_receipt"]:
                primary_method = "rust_executable_verification"
                primary_vtype = "numerically_tested"
            elif ev_state["rust_execution_recorded"]:
                primary_method = "recorded_execution_check"
                primary_vtype = "execution_recorded"
            elif ev_state["rust_check_registered"]:
                primary_method = "registered_rust_check_unverified"
                primary_vtype = "rust_check_registered"
            else:
                primary_method = "stated_derivation"
                primary_vtype = "reported_by_source"

            grouping_origin = (
                "declared_derivation"
                if len(joint_derivation_premises) <= 1
                else "structural_dag_inferred"
            )
            inference_steps.append({
                "step_id": f"step:{nid}:primary_derivation",
                "conclusion_id": nid,
                "conclusion_version": commit_sha,
                "method": primary_method,
                "grouping_origin": grouping_origin,
                "applicable_terms": contract["holds_on"],
                "jointly_required_premises": joint_derivation_premises,
                "verification_type": primary_vtype,
                "evidence_receipt": ev_state["lean_receipt"] or (ev_state["gated_receipts"][0] if ev_state["gated_receipts"] else None),
            })

        # 2. Discharge / extension steps (`extends_to` / `discharges`) — NEVER mark formally_checked unless discharging node has lean_receipt_verified!
        for idx_e, e in enumerate([x for x in inc_list if x.get("kind") in {"extends_to", "discharges"}], start=1):
            src_id = e["from"]
            src_ev = evidence_state_by_id.get(src_id, {})
            if src_ev.get("lean_receipt_verified"):
                ext_vtype = "formally_checked"
            elif src_ev.get("rust_current_receipt"):
                ext_vtype = "numerically_tested"
            elif src_ev.get("rust_execution_recorded"):
                ext_vtype = "execution_recorded"
            else:
                ext_vtype = "reported_by_source"
            inference_steps.append({
                "step_id": f"step:{nid}:{e.get('kind')}_{idx_e}_{src_id}",
                "conclusion_id": nid,
                "conclusion_version": commit_sha,
                "method": f"edge_{e.get('kind')}",
                "grouping_origin": "declared_derivation",
                "applicable_terms": contract["holds_on"],
                "jointly_required_premises": [
                    {
                        "premise_id": src_id,
                        "premise_version": commit_sha,
                        "edge_kind": e.get("kind"),
                        "is_jointly_required": True,
                        "note": e.get("reason") or e.get("note") or "",
                    }
                ],
                "verification_type": ext_vtype,
                "evidence_receipt": src_ev.get("lean_receipt") or (src_ev.get("gated_receipts", [None])[0] if src_ev.get("gated_receipts") else None),
            })

        # 3. Separate non-deductive motivation_links (`motivates_bridge`) from inference_steps
        motivation_links = [
            {
                "from_id": e["from"],
                "from_version": commit_sha,
                "to_id": nid,
                "to_version": commit_sha,
                "kind": e.get("kind", "motivates_bridge"),
                "note": e.get("reason") or e.get("note") or "",
            }
            for e in inc_list
            if e.get("kind") not in {"derives", "supplies_terms", "extends_to", "discharges"}
        ]

        content_for_hash = json.dumps(
            {
                "id": nid,
                "code": n.get("code", ""),
                "title": n.get("title", ""),
                "bucket": contract["bucket"],
                "status_detail": contract["status_detail"],
                "statement": stmt,
                **({"negative_witnesses": recorded_witnesses} if recorded_witnesses else {}),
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
            "evidence_state": ev_state,
            "tripartite_classification": ev_state["automated_tripartite_classification"],
            "human_reviewed": ev_state["human_reviewed"],
            "human_review_record": ev_state["human_review_record"],
            "statement": stmt,
            "holds_on": contract["holds_on"],
            "holds_on_definitions": holds_on_defs,
            "defines_terms": contract["defines_terms"],
            "discharged_by": contract["discharged_by"],
            "inference_steps": inference_steps,
            "motivation_links": motivation_links,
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
            "verification_mode": ev_state["gated_execution_summary"],
            "receipt_binding_scope": ev_state["receipt_binding_scope"],
            "counterexamples_and_excluded_scope": excluded_scope,
            "negative_witnesses": recorded_witnesses,
            "source_spans": [pointer for _, pointer in pointers],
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
        help="Maximum words per child retrieval chunk including context header (default: 320, fitting within 512-token embedding models)",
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

    with snapshot_blobs(repo_root, commit_sha) as (blobs, read_blob):
        export_snapshot(args, out_dir, commit_sha, blobs, read_blob)


@contextmanager
def snapshot_blobs(repo_root, revision):
    entries = subprocess.check_output(["git", "ls-tree", "-rz", revision], cwd=repo_root)
    blobs = {}
    for entry in entries.split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            _, kind, oid = meta.split()
            if kind == b"blob":
                blobs[path.decode("utf-8")] = oid
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=repo_root,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        def read_blob(path):
            oid = blobs[path]
            process.stdin.write(oid + b"\n")
            process.stdin.flush()
            got, kind, size = process.stdout.readline().split()
            data = process.stdout.read(int(size))
            if got != oid or kind != b"blob" or len(data) != int(size) or process.stdout.read(1) != b"\n":
                raise ValueError(f"Invalid Git blob response for {path}")
            return data
        try:
            yield blobs, read_blob
        finally:
            process.stdin.close()


def export_snapshot(args, out_dir, commit_sha, blobs, read_blob):
    @cache
    def git_show_json(path):
        return json.loads(read_blob(path)) if path in blobs else None

    @cache
    def source_digest(path):
        return hashlib.sha256(read_blob(path)).hexdigest()

    dag_path = "dag/derivation_dag.json"
    dag_raw = read_blob(dag_path) if dag_path in blobs else b"null"
    dag = json.loads(dag_raw)
    if not isinstance(dag, dict) or not isinstance(dag.get("nodes"), list):
        raise ValueError("Snapshot lacks a valid dag/derivation_dag.json")
    audit = git_show_json("dag/tripartite_correspondence_audit.json") or {}
    reloc_map = git_show_json("dag/derivations/lean_receipt_relocations.json") or {}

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

    source_spans = defaultdict(list)
    witnesses = defaultdict(list)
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

    tracked_set = set(blobs)
    target_entries = []
    for path, blob_sha in blobs.items():
        p_low = path.lower()
        if path.startswith("dag/derivations/") and p_low.endswith(".md"):
            target_entries.append((path, blob_sha))
        elif not args.markdown_only and args.include_code_and_experiments:
            if (path.startswith(("experiments/", "atlas/")) and p_low.endswith(".md")) or (
                path in cited_code_paths and p_low.endswith((".lean", ".rs", ".py", ".agda"))
            ):
                target_entries.append((path, blob_sha))

    target_entries.sort(key=lambda x: x[0])

    # Compute unified evidence_state for every DAG node against the exact Git snapshot
    evidence_state_by_id = {
        nid: resolve_evidence_state(
            nid=nid,
            nodes_by_id=nodes_by_id,
            audit_by_id=audit_by_id,
            in_edges=in_edges,
            tracked_set=tracked_set,
            reloc_map=reloc_map,
            git_json_loader=git_show_json,
            source_digest=source_digest,
        )
        for nid in nodes_by_id
    }

    paths_by_blob = defaultdict(list)
    for path, blob in target_entries:
        paths_by_blob[blob].append(path)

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
        for path, blob in target_entries:
            raw = read_blob(path)
            h = hashlib.sha256(raw).hexdigest()
            owners = sorted(file_owners.get(path, set()))
            source_category, role, edition, file_status, disposition = classify_source_file(path, owners, nodes_by_id)
            category_counts[source_category] += 1

            dup_group = paths_by_blob[blob]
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
            source_lines = text_str.splitlines() if edition == "active_codex" and role == "derivation_text" else []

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
                section_id = f"sec:{path}#s{sec_idx:04d}"
                if section_id in seen_section_ids:
                    raise ValueError(f"Duplicate section_id detected: {section_id}")
                seen_section_ids.add(section_id)

                doc_owner_claims, asserted_claims, mentioned_claims, section_status = classify_section_claims(
                    sec["heading_path"], sec["body"], owners, path, nodes_by_id
                )

                if edition == "active_codex" and role == "derivation_text" and path.startswith("dag/derivations/"):
                    heading_id = canonical_claim(sec["heading_path"])
                    if len(asserted_claims) == 1:
                        rid = asserted_claims[0]
                        if rid == heading_id or rid in owners:
                            start, end = sec["line_span"]
                            canonical = rid == heading_id and tuple(card_fields(sec)) == CARD_FIELDS
                            rank = (0 if canonical else 1, rid != heading_id, rid not in owners, path, start)
                            pointer = {"source_path": path, "source_blob_sha256": h,
                                       "line_span": [start, min(end, start + 89)],
                                       "kind": "canonical_card" if canonical else "asserted_section"}
                            add_source_pointer(source_spans, rid, rank, pointer)
                            named_ancestor = any(canonical_claim([label]) == rid for label in sec["heading_path"])
                            sole_owner = list(owners) == [rid] and not mentioned_claims
                            if named_ancestor or sole_owner:
                                witnesses[rid].extend(section_witnesses(sec, path, h, source_lines))

                    # A citation in a registered dossier gives a location, with no claim of authorship.
                    pending = set(owners).intersection(mentioned_claims)
                    if pending:
                        first, last = sec["line_span"]
                        for number, line in enumerate(source_lines[first - 1:last], first):
                            for match in re.finditer(r"\b(DER|OWE|IMG|TFQ)[-_](\d{1,5})\b", line, re.IGNORECASE):
                                rid = normalize_claim_token(*match.groups())
                                if rid not in pending:
                                    continue
                                pending.remove(rid)
                                pointer = {"kind": "registered_mention", "source_path": path,
                                           "source_blob_sha256": h, "line_span": [number, number]}
                                add_source_pointer(source_spans, rid, (3, True, True, path, number), pointer)
                            if not pending:
                                break

                # Build per-claim contract dictionary for asserted and mentioned claims
                # (plus doc_owner_claims when a file is owned by <= 8 claims, avoiding 1,000-claim repetition on shared files)
                relevant_cids = []
                owner_subset = doc_owner_claims if len(doc_owner_claims) <= 8 else []
                for c in asserted_claims + mentioned_claims + owner_subset:
                    if c not in relevant_cids:
                        relevant_cids.append(c)

                claims_by_id = {
                    cid: build_claim_contract(cid, nodes_by_id, audit_by_id, in_edges, evidence_state_by_id)
                    for cid in relevant_cids
                }

                # Attach holds_on at the section top level ONLY for asserted_claims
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

                # Coordinates and record IDs are snapshot metadata. Embed only semantic context and text.
                heading_context = " > ".join(sec["heading_path"])
                embedding_header = (
                    f"[Source: {path} | Heading: {heading_context} | "
                    f"Category: {source_category} | Edition: {edition} | Role: {role} | "
                    f"Section Status: {section_status} | Asserted Claims: {asserted_banner} | "
                    f"Mentioned Claims: {mentioned_banner}]\n\n"
                )
                embedding_text = embedding_header + sec["body"]
                embedding_text_sha256 = hashlib.sha256(embedding_text.encode("utf-8")).hexdigest()
                record_payload = f"{commit_sha}:{h}:{section_id}:{section_status}:{embedding_text_sha256}"
                record_sha256 = hashlib.sha256(record_payload.encode("utf-8")).hexdigest()

                # Reserve the chunk context header word count so full chunk text (header + body) is strictly <= args.max_chunk_words
                brief_heading = " ".join(heading_context.split()[:16])
                chunk_header = (
                    f"[Source: {path} | Heading: {brief_heading} | Edition: {edition} | "
                    f"Section Status: {section_status} | Claims: {','.join(asserted_claims[:8]) or 'none'} | "
                    f"Terms: {','.join(asserted_holds_on[:8]) or 'none'}]"
                )
                header_words = len(chunk_header.split())
                max_body_words = max(20, args.max_chunk_words - header_words)

                child_chunks = split_section_into_bounded_chunks(
                    body=sec["body"],
                    sec_line_start=sec["line_span"][0],
                    max_body_words=max_body_words,
                )
                child_chunk_ids = [
                    f"chk:{path}#s{sec_idx:04d}:c{c_idx:03d}"
                    for c_idx in range(1, len(child_chunks) + 1)
                ]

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
                    "raw_body": sec["body"],
                    "text": embedding_text,
                }
                sec_f.write(json.dumps(sec_record, ensure_ascii=False, sort_keys=True) + "\n")
                exported_sec_count += 1
                total_sections += 1

                # Write bounded child chunks
                for c_idx, (cid_str, c_info) in enumerate(zip(child_chunk_ids, child_chunks), start=1):
                    if cid_str in seen_chunk_ids:
                        raise ValueError(f"Duplicate chunk_id detected: {cid_str}")
                    seen_chunk_ids.add(cid_str)

                    c_body = c_info["body"]
                    c_span = c_info["line_span"]
                    chunk_embedding_text = f"{chunk_header}\n\n{c_body}"
                    chk_emb_sha = hashlib.sha256(chunk_embedding_text.encode("utf-8")).hexdigest()
                    chk_rec_sha = hashlib.sha256(f"{commit_sha}:{h}:{cid_str}:{chk_emb_sha}".encode("utf-8")).hexdigest()

                    chk_record = {
                        "chunk_id": cid_str,
                        "parent_section_id": section_id,
                        "doc_id": doc_id,
                        "chunk_ordinal": c_idx,
                        "total_chunks_in_section": len(child_chunks),
                        "is_continuation": c_info["is_continuation"],
                        "continuation_of_chunk": child_chunk_ids[c_idx - 2] if c_idx > 1 else None,
                        "snapshot_revision": commit_sha,
                        "source_path": path,
                        "source_blob_sha256": h,
                        "source_category": source_category,
                        "heading_path": sec["heading_path"],
                        "line_span": c_span,
                        "section_line_span": sec["line_span"],
                        "role": role,
                        "edition": edition,
                        "section_status": section_status,
                        "asserted_claims": asserted_claims,
                        "mentioned_claims": mentioned_claims,
                        "claims_by_id": {k: claims_by_id[k] for k in asserted_claims if k in claims_by_id},
                        "holds_on": asserted_holds_on,
                        "body_word_count": len(c_body.split()),
                        "word_count": len(chunk_embedding_text.split()),
                        "embedding_text_sha256": chk_emb_sha,
                        "record_sha256": chk_rec_sha,
                        "raw_body": c_body,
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
    dag_digest = hashlib.sha256(dag_raw).hexdigest()
    for rid, kind, line in dag_source_lines(dag_raw):
        pointer = {"kind": kind, "source_path": dag_path, "source_blob_sha256": dag_digest,
                   "line_span": [line, line]}
        add_source_pointer(source_spans, rid, (2, False, False, dag_path, line), pointer)

    cards = build_result_cards(
        dag=dag,
        nodes_by_id=nodes_by_id,
        audit_by_id=audit_by_id,
        in_edges=in_edges,
        out_edges=out_edges,
        term_definitions=term_definitions,
        evidence_state_by_id=evidence_state_by_id,
        commit_sha=commit_sha,
        source_spans=source_spans,
        witnesses=witnesses,
    )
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
            "exported_section_count", "exported_chunk_count", "alias_target", "exclusion_reason",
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

    sec_sha = file_sha256(sections_path)
    chk_sha = file_sha256(chunks_path)
    crd_sha = file_sha256(cards_path)
    man_sha = file_sha256(manifest_jsonl_path)
    summary = {
        "embedding_text_format": "semantic_header_v2",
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

