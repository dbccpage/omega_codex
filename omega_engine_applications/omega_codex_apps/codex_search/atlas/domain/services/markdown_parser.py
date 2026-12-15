"""Pure domain services for Markdown parsing, chunk splitting, witness extraction, and claim classification."""

from __future__ import annotations

import json
from pathlib import PurePosixPath
import re
from typing import Any, Iterator

from ..models import (
    BoundedChunk,
    MarkdownSection,
    SectionClaimClassification,
    SourceClassification,
)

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
    "Statement",
    "Holds On (Terms)",
    "Discharges / Extends",
    "Counterexamples / Excluded Scope",
    "Lean / Rust / Receipt Pointers",
)
CARD_HEADING = re.compile(r"^(DER|OWE|IMG|TFQ)-(\d+):\s+\S", re.IGNORECASE)
CARD_FIELD = re.compile(r"^\s*(?:[-*]\s+)?\*\*([^*]+?)\*\*\s*:?\s+(.+)$")
WITNESS_LINE = re.compile(r"^(countermodel|obstructs):\s+(.+)$", re.IGNORECASE)


def slugify(text: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9]+", "-", text.strip().lower()).strip("-")
    return s or "section"


def normalize_claim_token(prefix: str, num: str) -> str:
    prefix = prefix.upper()
    if prefix in {"DER", "OWE", "IMG"} and len(num) == 1:
        return f"{prefix}-0{num}"
    if prefix in {"DER", "OWE", "IMG"} and len(num) == 2 and num.startswith("0"):
        return f"{prefix}-{num}"
    return f"{prefix}-{int(num):02d}" if (prefix in {"DER", "OWE", "IMG"} and len(num) <= 2) else f"{prefix}-{num}"


def classify_source_file(rel_path: str, owners: list[str], nodes_by_id: dict[str, Any]) -> SourceClassification:
    """Classify a tracked source path into category, role, edition, file_status, disposition."""
    p = PurePosixPath(rel_path)
    ext = p.suffix.lower()
    parts = rel_path.split("/")
    top = parts[2] if (rel_path.startswith("dag/derivations/") and len(parts) > 3) else (parts[0] if parts else "<root>")
    name_low = p.name.lower()

    if rel_path.startswith(("lean4/", "code/rust/", "agda/", "fm/agda/")):
        if "/recovered_sources/" in rel_path:
            edition = "recovered_source"
            source_category = "historical_and_superseded"
        else:
            edition = "active_codex"
            source_category = "lean_rust_python_source"
    elif rel_path.startswith("experiments/"):
        edition = "active_codex"
        source_category = "research_experiments"
    elif rel_path.startswith(("atlas/papers/", "atlas/archive/")):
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
        or nodes_by_id.get(owner, {}).get("status_detail")
        in {"ARCHIVED_UNREPLAYED_PAPER", "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"}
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
        statuses: set[str] = set()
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

    return SourceClassification(
        source_category=source_category,
        role=role,
        edition=edition,
        file_status=file_status,
        disposition=disposition,
    )


def split_markdown_sections(md_text: str) -> list[MarkdownSection]:
    """Split Markdown at #, ##, ### boundaries while tracking code fences and display math."""
    lines = md_text.splitlines()
    if not lines:
        return [
            MarkdownSection(
                heading_path=("Document",),
                heading="Document",
                line_span=(1, 1),
                body="",
            )
        ]

    sections: list[MarkdownSection] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    in_math = False
    heading_stack: dict[int, str] = {}

    cur_start = 1
    cur_lines: list[str] = []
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
                    sections.append(
                        MarkdownSection(
                            heading_path=tuple(cur_path),
                            heading=cur_heading,
                            line_span=(cur_start, idx - 1),
                            body=body_text,
                        )
                    )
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
        sections.append(
            MarkdownSection(
                heading_path=tuple(cur_path),
                heading=cur_heading,
                line_span=(cur_start, len(lines)),
                body=body_text,
            )
        )

    return sections


def split_section_into_bounded_chunks(
    body: str,
    sec_line_start: int,
    max_body_words: int,
) -> list[BoundedChunk]:
    """Split a section body into bounded chunks preserving line breaks, indentation, and fences."""
    max_body_words = max(20, max_body_words)
    lines = body.splitlines()
    if not lines:
        return [BoundedChunk(body="", line_span=(sec_line_start, sec_line_start), is_continuation=False)]

    total_words = sum(len(ln.split()) for ln in lines)
    if total_words <= max_body_words:
        return [
            BoundedChunk(
                body=body,
                line_span=(sec_line_start, sec_line_start + len(lines) - 1),
                is_continuation=False,
            )
        ]

    fence_open_re = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

    chunks: list[BoundedChunk] = []
    cur_lines: list[str] = []
    cur_words = 0
    cur_start_idx = 0

    in_fence = False
    fence_char = ""
    fence_len = 0
    fence_open_line = ""

    def flush_chunk(end_idx: int, reopen_fence: bool) -> None:
        nonlocal cur_lines, cur_words, cur_start_idx
        if not cur_lines:
            return
        out_lines = list(cur_lines)
        if reopen_fence and in_fence:
            out_lines.append(fence_char * fence_len)
        chunks.append(
            BoundedChunk(
                body="\n".join(out_lines),
                line_span=(sec_line_start + cur_start_idx, sec_line_start + end_idx),
                is_continuation=len(chunks) > 0,
            )
        )
        cur_lines = []
        cur_words = 0
        cur_start_idx = end_idx + 1
        if reopen_fence and in_fence:
            cur_lines.append(fence_open_line)
            cur_words += len(fence_open_line.split())

    for idx, line in enumerate(lines):
        lw = len(line.split())
        fence_allowance = 2 if in_fence else 0

        if cur_lines and (cur_words + lw + fence_allowance > max_body_words):
            flush_chunk(idx - 1, reopen_fence=True)

        if lw > max_body_words and not in_fence:
            indent_match = re.match(r"^(\s*)", line)
            indent = indent_match.group(1) if indent_match else ""
            lwords = line.split()
            for w_i in range(0, len(lwords), max_body_words):
                seg = indent + " ".join(lwords[w_i : w_i + max_body_words])
                chunks.append(
                    BoundedChunk(
                        body=seg,
                        line_span=(sec_line_start + idx, sec_line_start + idx),
                        is_continuation=len(chunks) > 0,
                    )
                )
            cur_start_idx = idx + 1
            continue

        cur_lines.append(line)
        cur_words += lw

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

    return (
        chunks
        if chunks
        else [
            BoundedChunk(
                body=body,
                line_span=(sec_line_start, sec_line_start + len(lines) - 1),
                is_continuation=False,
            )
        ]
    )


def canonical_claim(heading_path: list[str] | tuple[str, ...]) -> str | None:
    match = CARD_HEADING.match(heading_path[-1]) if heading_path else None
    return normalize_claim_token(*match.groups()) if match else None


def card_fields(section: dict[str, Any]) -> list[str]:
    """Read the leading bold fields of a claim section in source order."""
    fields: list[str] = []
    for line in section["body"].splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        match = CARD_FIELD.match(line)
        if not match:
            break
        fields.append(match[1].rstrip(":"))
    return fields


def dag_source_lines(raw: bytes) -> Iterator[tuple[str, str, int]]:
    """Locate actual top-level node fields in committed dag/derivation_dag.json."""
    text = raw.decode("utf-8-sig")
    decoder = json.JSONDecoder()
    whitespace = re.compile(r"\s*")

    def advance(offset: int) -> int:
        return whitespace.match(text, offset).end()

    def fields(start: int) -> Iterator[tuple[str, int]]:
        offset = advance(start + 1)
        while text[offset] != "}":
            key, end = decoder.raw_decode(text, offset)
            value = advance(advance(end) + 1)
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


def add_source_pointer(spans: dict[str, list[Any]], claim_id: str, rank: tuple[Any, ...], pointer: dict[str, Any]) -> None:
    candidates = sorted([*spans[claim_id], (rank, pointer)], key=lambda item: item[0])
    distinct: dict[str, Any] = {}
    for entry in candidates:
        distinct.setdefault(entry[1]["source_path"], entry)
    spans[claim_id] = list(distinct.values())[:2]


def section_witnesses(section: dict[str, Any], path: str, digest: str, source_lines: list[str]) -> list[dict[str, Any]]:
    """Read explicit countermodel/obstructs witness lines from prose outside code/math/quotes."""
    records: list[dict[str, Any]] = []
    fence: str | None = None
    in_math = False
    start, end = section["line_span"]
    for number, line in enumerate(source_lines[start - 1 : end], start):
        stripped = line.strip()
        marker = re.match(r"^(\x60{3,}|~{3,})", stripped)
        if marker:
            run = marker[1]
            if fence is None:
                fence = run
            elif run[0] == fence[0] and len(run) >= len(fence) and not stripped[len(run) :].strip():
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
                records.append(
                    {
                        "kind": witness[1].lower(),
                        "text": witness[2],
                        "source_path": path,
                        "line_span": [number, number],
                        "source_blob_sha256": digest,
                    }
                )
    return records


def classify_section_claims(
    heading_path: list[str] | tuple[str, ...],
    body: str,
    doc_owners: list[str],
    rel_path: str,
    nodes_by_id: dict[str, Any],
) -> SectionClaimClassification:
    """Conservatively separate document_owner_claims, asserted_claims, and mentioned_claims."""
    claim_re = re.compile(r"\b(DER|OWE|TFQ|IMG)[-_]([0-9]{1,5})\b", re.IGNORECASE)

    immediate_heading = heading_path[-1] if heading_path else ""
    heading_is_open_topic = bool(OPEN_OR_UNRESOLVED_HEADING_RE.search(immediate_heading))
    heading_is_comparative = bool(COMPARATIVE_OR_CITATION_HEADING_RE.search(immediate_heading))

    imm_heading_claims: list[str] = []
    for m in claim_re.finditer(immediate_heading):
        cid = normalize_claim_token(m.group(1), m.group(2))
        if cid not in imm_heading_claims:
            imm_heading_claims.append(cid)

    ancestor_heading_claims: list[str] = []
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

    body_claims: list[str] = []
    positively_asserted_in_body: list[str] = []
    negated_or_contrasted_in_body: set[str] = set()

    for sent in re.split(r"(?<=[.!?;])\s+|\n+", body):
        sent_cids: list[str] = []
        for m in claim_re.finditer(sent):
            cid = normalize_claim_token(m.group(1), m.group(2))
            if cid not in body_claims:
                body_claims.append(cid)
            if cid not in sent_cids:
                sent_cids.append(cid)
        if not sent_cids:
            continue
        for clause in re.split(r"[;,]|\bwhile\b|\bwhereas\b|\bbut\b", sent, flags=re.IGNORECASE):
            clause_cids = [normalize_claim_token(m.group(1), m.group(2)) for m in claim_re.finditer(clause)]
            if not clause_cids:
                continue
            if NEGATED_CLAIM_CONTEXT_RE.search(clause):
                for c in clause_cids:
                    negated_or_contrasted_in_body.add(c)
            else:
                for c in clause_cids:
                    if c not in positively_asserted_in_body:
                        positively_asserted_in_body.append(c)

    file_claim = None
    m_file = re.match(r"^(der|owe|tfq|img)[-_]([0-9]+)", PurePosixPath(rel_path).name.lower())
    if m_file:
        file_claim = normalize_claim_token(m_file.group(1), m_file.group(2))

    subject = canonical_claim(heading_path)
    if subject in nodes_by_id and tuple(card_fields({"body": body})) == CARD_FIELDS:
        asserted = [subject]
    elif heading_is_comparative:
        asserted = []
    elif imm_heading_claims:
        if NEGATED_CLAIM_CONTEXT_RE.search(immediate_heading):
            asserted = []
        else:
            asserted = list(imm_heading_claims)
    elif heading_is_open_topic:
        owed_in_body = [
            c
            for c in body_claims
            if c not in negated_or_contrasted_in_body
            and (c.startswith("OWE-") or nodes_by_id.get(c, {}).get("bucket") == "OWED")
        ]
        asserted = list(owed_in_body) if len(owed_in_body) == 1 else []
    elif ancestor_heading_claims:
        non_neg_body = [c for c in body_claims if c not in negated_or_contrasted_in_body]
        if not non_neg_body or set(non_neg_body).issubset(set(ancestor_heading_claims)):
            asserted = list(ancestor_heading_claims)
        else:
            asserted = []
    else:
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
    mentioned: list[str] = []
    for c in imm_heading_claims + ancestor_heading_claims + body_claims:
        if c not in asserted_set and c not in mentioned:
            mentioned.append(c)

    if asserted:
        statuses: list[str] = []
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

    return SectionClaimClassification(
        document_owner_claims=tuple(sorted(doc_owners)),
        asserted_claims=tuple(asserted),
        mentioned_claims=tuple(mentioned),
        section_status=section_status,
    )
