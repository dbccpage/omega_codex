#!/usr/bin/env python3
"""Local SQLite + FTS5 Research Memory & Bounded Evidence Packet Builder for Omega Codex.

Implements the free 3-layer architecture recommended in the PR #515 review:
- Layer 1: Original evidence in Git (`fetch-source` at exact snapshot commit, path, and line span).
- Layer 2: Compact Result Cards (`result_cards` table + `claim_theorems`, `claim_dependencies`, `inference_steps`, `step_premises`, `motivation_links`).
- Layer 3: Exact identifier lookup, FTS5 BM25 search with pre-LIMIT SQL filtering, typed dependency/discharge traversal,
  and strict atomic-bundle bounded evidence packet assembly (`build-packet`).
- Optional Backend: OpenAI Vector Store direct `vector_stores.search` adapter (`openai-inventory`, `openai-search`)
  with strict zero-budget guard (never calls external endpoints unless `--allow-openai` and `OPENAI_API_KEY` are supplied).
"""
import argparse
import hashlib
import json
import math
import os
import re
import sqlite3
import subprocess
import urllib.error
import urllib.request
from contextlib import contextmanager
from contextlib import closing
from pathlib import Path

DEFAULT_OPENAI_STORES = [
    "vs_6afe8c5b70008191b26eb42c46186f49",
    "vs_6aff20e304608191aae6483eab1d590b",
    "vs_6b0285ff175881918e93ad23bd423242",
]

TOKEN_ESTIMATE_METHOD = "max_words_x1.35_and_utf8_bytes_div4"


def estimate_tokens(text: str) -> int:
    # A size floor accounts for code, identifiers and long strings without spaces.
    return max(1, math.ceil(len(text.split()) * 1.35), math.ceil(len(text.encode("utf-8")) / 4))


def packet_wire_size(packet: dict) -> int:
    # Include the digits of the reported estimate in the measured output.
    measured = dict(packet)
    estimate = 0
    while True:
        measured["estimated_tokens_used"] = estimate
        size = estimate_tokens(json.dumps(measured, ensure_ascii=False) + "\n")
        if size == estimate:
            return size
        estimate = size


def init_db(conn: sqlite3.Connection):
    conn.executescript(
        """
        PRAGMA journal_mode=WAL;
        CREATE TABLE IF NOT EXISTS snapshots (
            snapshot_revision TEXT PRIMARY KEY,
            declared_input_scope TEXT,
            total_cards INTEGER,
            total_sections INTEGER,
            total_chunks INTEGER
        );

        CREATE TABLE IF NOT EXISTS result_cards (
            snapshot_revision TEXT,
            result_id TEXT,
            code TEXT,
            title TEXT,
            layer TEXT,
            bucket TEXT,
            status_detail TEXT,
            effective_status TEXT,
            tripartite_classification TEXT,
            statement TEXT,
            holds_on_json TEXT,
            holds_on_definitions_json TEXT,
            defines_terms_json TEXT,
            discharged_by_json TEXT,
            incoming_dependencies_json TEXT,
            outgoing_dependencies_json TEXT,
            lean_module TEXT,
            lean_file TEXT,
            lean_theorems_json TEXT,
            lean_receipt TEXT,
            rust_checks_json TEXT,
            rust_modules_json TEXT,
            doc_refs_json TEXT,
            verification_mode TEXT,
            receipt_binding_scope TEXT,
            counterexamples_json TEXT,
            card_json TEXT,
            PRIMARY KEY (snapshot_revision, result_id)
        );

        CREATE INDEX IF NOT EXISTS idx_cards_result_id ON result_cards(result_id);
        CREATE INDEX IF NOT EXISTS idx_cards_code ON result_cards(code);
        CREATE INDEX IF NOT EXISTS idx_cards_lean_module ON result_cards(lean_module);
        CREATE INDEX IF NOT EXISTS idx_cards_effective_status ON result_cards(effective_status);

        CREATE TABLE IF NOT EXISTS claim_theorems (
            snapshot_revision TEXT,
            result_id TEXT,
            theorem_name TEXT,
            lean_module TEXT,
            lean_file TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_thm_name ON claim_theorems(theorem_name);
        CREATE INDEX IF NOT EXISTS idx_thm_rid ON claim_theorems(result_id);

        CREATE TABLE IF NOT EXISTS claim_dependencies (
            snapshot_revision TEXT,
            from_id TEXT,
            to_id TEXT,
            kind TEXT,
            note TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_dep_from ON claim_dependencies(from_id);
        CREATE INDEX IF NOT EXISTS idx_dep_to ON claim_dependencies(to_id);

        CREATE TABLE IF NOT EXISTS inference_steps (
            snapshot_revision TEXT,
            step_id TEXT,
            conclusion_id TEXT,
            conclusion_version TEXT,
            method TEXT,
            grouping_origin TEXT,
            applicable_terms_json TEXT,
            verification_type TEXT,
            evidence_receipt TEXT,
            PRIMARY KEY (snapshot_revision, step_id)
        );
        CREATE INDEX IF NOT EXISTS idx_step_conc ON inference_steps(conclusion_id);

        CREATE TABLE IF NOT EXISTS step_premises (
            snapshot_revision TEXT,
            step_id TEXT,
            premise_id TEXT,
            premise_version TEXT,
            edge_kind TEXT,
            is_jointly_required INTEGER,
            note TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_step_prem_step ON step_premises(step_id);
        CREATE INDEX IF NOT EXISTS idx_step_prem_id ON step_premises(premise_id);

        CREATE TABLE IF NOT EXISTS motivation_links (
            snapshot_revision TEXT,
            from_id TEXT,
            from_version TEXT,
            to_id TEXT,
            to_version TEXT,
            kind TEXT,
            note TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_mot_from ON motivation_links(from_id);
        CREATE INDEX IF NOT EXISTS idx_mot_to ON motivation_links(to_id);

        CREATE TABLE IF NOT EXISTS sections (
            snapshot_revision TEXT,
            section_id TEXT,
            doc_id TEXT,
            source_path TEXT,
            source_blob_sha256 TEXT,
            source_category TEXT,
            role TEXT,
            edition TEXT,
            section_status TEXT,
            heading_path_json TEXT,
            line_start INTEGER,
            line_end INTEGER,
            asserted_claims_json TEXT,
            mentioned_claims_json TEXT,
            holds_on_json TEXT,
            word_count INTEGER,
            embedding_text_sha256 TEXT,
            record_sha256 TEXT,
            text TEXT,
            section_json TEXT,
            PRIMARY KEY (snapshot_revision, section_id)
        );
        CREATE INDEX IF NOT EXISTS idx_sec_id ON sections(section_id);
        CREATE INDEX IF NOT EXISTS idx_sec_path ON sections(source_path);
        CREATE INDEX IF NOT EXISTS idx_sec_emb_sha ON sections(embedding_text_sha256);

        CREATE TABLE IF NOT EXISTS chunks (
            snapshot_revision TEXT,
            chunk_id TEXT,
            parent_section_id TEXT,
            doc_id TEXT,
            chunk_ordinal INTEGER,
            total_chunks_in_section INTEGER,
            source_path TEXT,
            source_blob_sha256 TEXT,
            source_category TEXT,
            role TEXT,
            edition TEXT,
            section_status TEXT,
            line_start INTEGER,
            line_end INTEGER,
            asserted_claims_json TEXT,
            mentioned_claims_json TEXT,
            holds_on_json TEXT,
            word_count INTEGER,
            embedding_text_sha256 TEXT,
            record_sha256 TEXT,
            text TEXT,
            chunk_json TEXT,
            PRIMARY KEY (snapshot_revision, chunk_id)
        );
        CREATE INDEX IF NOT EXISTS idx_chk_id ON chunks(chunk_id);
        CREATE INDEX IF NOT EXISTS idx_chk_parent ON chunks(parent_section_id);
        CREATE INDEX IF NOT EXISTS idx_chk_emb_sha ON chunks(embedding_text_sha256);

        CREATE VIRTUAL TABLE IF NOT EXISTS fts_cards USING fts5(
            snapshot_revision UNINDEXED,
            result_id,
            code,
            title,
            statement,
            holds_on,
            lean_theorems,
            counterexamples
        );

        CREATE VIRTUAL TABLE IF NOT EXISTS fts_chunks USING fts5(
            snapshot_revision UNINDEXED,
            chunk_id UNINDEXED,
            parent_section_id UNINDEXED,
            source_path,
            source_category,
            edition,
            section_status,
            asserted_claims,
            holds_on,
            heading_path,
            text
        );
        """
    )
    # Backwards-compatible column migration if an existing DB had inference_steps without grouping_origin
    cols = [r[1] for r in conn.execute("PRAGMA table_info(inference_steps)").fetchall()]
    if "grouping_origin" not in cols:
        conn.execute("ALTER TABLE inference_steps ADD COLUMN grouping_origin TEXT DEFAULT 'structural_dag_inferred'")


def _validate_export_bundle(export_dir: Path) -> tuple[dict, str, Path, Path, Path, Path]:
    """Validate that export_summary.json and all 4 JSONL files exist, match their recorded
    SHA-256 digests and exact row counts, and that every row's snapshot_revision (and
    claim_version / premise_version) equals summary['snapshot_revision'].
    Raises ValueError before any database write if any check fails.
    """
    summary_file = export_dir / "export_summary.json"
    if not summary_file.exists():
        raise ValueError(f"Missing export_summary.json in {export_dir}")

    summary = json.loads(summary_file.read_text(encoding="utf-8"))
    snap = summary.get("snapshot_revision", "")
    if not snap or not re.fullmatch(r"[0-9a-fA-F]{4,40}", snap):
        raise ValueError(f"Invalid snapshot_revision in export_summary.json: {snap!r}")

    cards_file = export_dir / "result_cards.jsonl"
    sec_file = export_dir / "vertex_ai_sections.jsonl"
    chk_file = export_dir / "vertex_ai_chunks.jsonl"
    man_file = export_dir / "vertex_ai_manifest.jsonl"

    for p in (cards_file, sec_file, chk_file, man_file):
        if not p.exists():
            raise ValueError(f"Missing required export file: {p}")

    # Verify SHA-256 digests when present in export_summary.json
    sha_checks = [
        (cards_file, "result_cards_jsonl_sha256"),
        (sec_file, "sections_jsonl_sha256"),
        (chk_file, "chunks_jsonl_sha256"),
        (man_file, "manifest_jsonl_sha256"),
    ]
    for fpath, sha_key in sha_checks:
        expected_sha = summary.get(sha_key)
        if not isinstance(expected_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", expected_sha):
            raise ValueError(f"Missing or invalid {sha_key}")
        with fpath.open("rb") as stream:
            actual_sha = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual_sha != expected_sha:
            raise ValueError(f"SHA-256 mismatch for {fpath.name}: expected {expected_sha}, actual={actual_sha}")

    for key in ("total_result_cards", "total_exported_sections", "total_exported_chunks", "manifest_rows"):
        if type(summary.get(key)) is not int or summary[key] < 0:
            raise ValueError(f"Missing or invalid {key}")

    return summary, snap, cards_file, sec_file, chk_file, man_file


@contextmanager
def _verified_export_lines(path: Path, expected_digest: str):
    """Bind the rows actually read by the transaction to their exported digest."""
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        def lines():
            for raw in stream:
                digest.update(raw)
                yield raw.decode("utf-8")

        yield lines()
    if digest.hexdigest() != expected_digest:
        raise ValueError(f"SHA-256 mismatch for {path.name} during import")


def cmd_build_db(export_dir: Path, db_path: Path):
    summary, snap, cards_file, sec_file, chk_file, man_file = _validate_export_bundle(export_dir)

    db_path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(db_path))
    init_db(conn)

    try:
        # Execute entire snapshot replacement + validation inside a single atomic transaction
        with conn:
            for tbl in (
                "snapshots",
                "result_cards",
                "claim_theorems",
                "claim_dependencies",
                "inference_steps",
                "step_premises",
                "motivation_links",
                "sections",
                "chunks",
                "fts_cards",
                "fts_chunks",
            ):
                conn.execute(f"DELETE FROM {tbl} WHERE snapshot_revision = ?", (snap,))

            cards_count = 0
            with _verified_export_lines(cards_file, summary["result_cards_jsonl_sha256"]) as f:
                for line in f:
                    if not line.strip():
                        continue
                    c = json.loads(line)
                    row_snap = c.get("snapshot_revision")
                    row_ver = c.get("claim_version", row_snap)
                    if row_snap != snap or row_ver != snap:
                        raise ValueError(
                            f"Result card {c.get('result_id')} has snapshot_revision={row_snap!r}, "
                            f"claim_version={row_ver!r}, expected {snap!r}"
                        )
                    rid = c["result_id"]
                    conn.execute(
                        """
                        INSERT INTO result_cards VALUES (
                            ?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?
                        )
                        """,
                        (
                            snap,
                            rid,
                            c.get("code", ""),
                            c.get("title", ""),
                            c.get("layer", ""),
                            c.get("bucket", ""),
                            c.get("status_detail", ""),
                            c.get("effective_status", ""),
                            c.get("tripartite_classification", ""),
                            c.get("statement", ""),
                            json.dumps(c.get("holds_on", [])),
                            json.dumps(c.get("holds_on_definitions", {})),
                            json.dumps(c.get("defines_terms", [])),
                            json.dumps(c.get("discharged_by", [])),
                            json.dumps(c.get("incoming_dependencies", [])),
                            json.dumps(c.get("outgoing_dependencies", [])),
                            c.get("lean_module"),
                            c.get("lean_file"),
                            json.dumps(c.get("lean_theorems", [])),
                            c.get("lean_receipt"),
                            json.dumps(c.get("rust_checks", [])),
                            json.dumps(c.get("rust_modules", [])),
                            json.dumps(c.get("doc_refs", [])),
                            c.get("verification_mode", "NONE"),
                            c.get("receipt_binding_scope", ""),
                            json.dumps(c.get("counterexamples_and_excluded_scope", [])),
                            line.strip(),
                        ),
                    )
                    for thm in c.get("lean_theorems", []):
                        conn.execute(
                            "INSERT INTO claim_theorems VALUES (?,?,?,?,?)",
                            (snap, rid, thm, c.get("lean_module"), c.get("lean_file")),
                        )
                    for dep in c.get("incoming_dependencies", []):
                        conn.execute(
                            "INSERT INTO claim_dependencies VALUES (?,?,?,?,?)",
                            (snap, dep["from"], rid, dep["kind"], dep.get("note", "")),
                        )
                    for st in c.get("inference_steps", []):
                        st_ver = st.get("conclusion_version", snap)
                        if st_ver != snap:
                            raise ValueError(
                                f"Inference step {st.get('step_id')} conclusion_version={st_ver!r} != {snap!r}"
                            )
                        conn.execute(
                            "INSERT INTO inference_steps VALUES (?,?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                st["step_id"],
                                st["conclusion_id"],
                                st_ver,
                                st["method"],
                                st.get("grouping_origin", "structural_dag_inferred"),
                                json.dumps(st.get("applicable_terms", [])),
                                st.get("verification_type", ""),
                                st.get("evidence_receipt"),
                            ),
                        )
                        for pr in st.get("jointly_required_premises", []):
                            pr_ver = pr.get("premise_version", snap)
                            if pr_ver != snap:
                                raise ValueError(
                                    f"Premise {pr.get('premise_id')} on {st.get('step_id')} has premise_version={pr_ver!r} != {snap!r}"
                                )
                            conn.execute(
                                "INSERT INTO step_premises VALUES (?,?,?,?,?,?,?)",
                                (
                                    snap,
                                    st["step_id"],
                                    pr["premise_id"],
                                    pr_ver,
                                    pr["edge_kind"],
                                    1 if pr.get("is_jointly_required", True) else 0,
                                    pr.get("note", ""),
                                ),
                            )
                    for ml in c.get("motivation_links", []):
                        conn.execute(
                            "INSERT INTO motivation_links VALUES (?,?,?,?,?,?,?)",
                            (
                                snap,
                                ml["from_id"],
                                ml.get("from_version", snap),
                                ml["to_id"],
                                ml.get("to_version", snap),
                                ml.get("kind", "motivates_bridge"),
                                ml.get("note", ""),
                            ),
                        )
                    conn.execute(
                        "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?)",
                        (
                            snap,
                            rid,
                            c.get("code", ""),
                            c.get("title", ""),
                            c.get("statement", ""),
                            " ".join(c.get("holds_on", [])),
                            " ".join(c.get("lean_theorems", [])),
                            " ".join(c.get("counterexamples_and_excluded_scope", [])),
                        ),
                    )
                    cards_count += 1

            sec_count = 0
            with _verified_export_lines(sec_file, summary["sections_jsonl_sha256"]) as f:
                for line in f:
                    if not line.strip():
                        continue
                    s = json.loads(line)
                    if s.get("snapshot_revision") != snap:
                        raise ValueError(
                            f"Section {s.get('section_id')} has snapshot_revision={s.get('snapshot_revision')!r} != {snap!r}"
                        )
                    conn.execute(
                        """
                        INSERT INTO sections VALUES (
                            ?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?
                        )
                        """,
                        (
                            snap,
                            s["section_id"],
                            s["doc_id"],
                            s["source_path"],
                            s["source_blob_sha256"],
                            s["source_category"],
                            s["role"],
                            s["edition"],
                            s["section_status"],
                            json.dumps(s["heading_path"]),
                            s["line_span"][0],
                            s["line_span"][1],
                            json.dumps(s["asserted_claims"]),
                            json.dumps(s["mentioned_claims"]),
                            json.dumps(s["holds_on"]),
                            s["word_count"],
                            s["embedding_text_sha256"],
                            s["record_sha256"],
                            s["text"],
                            line.strip(),
                        ),
                    )
                    sec_count += 1

            chk_count = 0
            with _verified_export_lines(chk_file, summary["chunks_jsonl_sha256"]) as f:
                for line in f:
                    if not line.strip():
                        continue
                    ck = json.loads(line)
                    if ck.get("snapshot_revision") != snap:
                        raise ValueError(
                            f"Chunk {ck.get('chunk_id')} has snapshot_revision={ck.get('snapshot_revision')!r} != {snap!r}"
                        )
                    conn.execute(
                        """
                        INSERT INTO chunks VALUES (
                            ?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?
                        )
                        """,
                        (
                            snap,
                            ck["chunk_id"],
                            ck["parent_section_id"],
                            ck["doc_id"],
                            ck["chunk_ordinal"],
                            ck["total_chunks_in_section"],
                            ck["source_path"],
                            ck["source_blob_sha256"],
                            ck["source_category"],
                            ck["role"],
                            ck["edition"],
                            ck["section_status"],
                            ck["line_span"][0],
                            ck["line_span"][1],
                            json.dumps(ck["asserted_claims"]),
                            json.dumps(ck["mentioned_claims"]),
                            json.dumps(ck["holds_on"]),
                            ck["word_count"],
                            ck["embedding_text_sha256"],
                            ck["record_sha256"],
                            ck["text"],
                            line.strip(),
                        ),
                    )
                    conn.execute(
                        "INSERT INTO fts_chunks VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                        (
                            snap,
                            ck["chunk_id"],
                            ck["parent_section_id"],
                            ck["source_path"],
                            ck["source_category"],
                            ck["edition"],
                            ck["section_status"],
                            " ".join(ck["asserted_claims"]),
                            " ".join(ck["holds_on"]),
                            " > ".join(ck["heading_path"]),
                            ck["text"],
                        ),
                    )
                    chk_count += 1

            man_count = 0
            with _verified_export_lines(man_file, summary["manifest_jsonl_sha256"]) as f:
                for line in f:
                    if not line.strip():
                        continue
                    m = json.loads(line)
                    if m.get("snapshot_revision") != snap:
                        raise ValueError(
                            f"Manifest row for {m.get('path')} has snapshot_revision={m.get('snapshot_revision')!r} != {snap!r}"
                        )
                    man_count += 1

            # Verify exact row counts against export_summary.json
            if "total_result_cards" in summary and cards_count != summary["total_result_cards"]:
                raise ValueError(
                    f"Result card count mismatch: summary total_result_cards={summary['total_result_cards']}, actual={cards_count}"
                )
            if "total_exported_sections" in summary and sec_count != summary["total_exported_sections"]:
                raise ValueError(
                    f"Section count mismatch: summary total_exported_sections={summary['total_exported_sections']}, actual={sec_count}"
                )
            if "total_exported_chunks" in summary and chk_count != summary["total_exported_chunks"]:
                raise ValueError(
                    f"Chunk count mismatch: summary total_exported_chunks={summary['total_exported_chunks']}, actual={chk_count}"
                )
            if "manifest_rows" in summary and man_count != summary["manifest_rows"]:
                raise ValueError(
                    f"Manifest row count mismatch: summary manifest_rows={summary['manifest_rows']}, actual={man_count}"
                )

            conn.execute(
                "INSERT INTO snapshots VALUES (?,?,?,?,?)",
                (snap, summary.get("declared_input_scope", ""), cards_count, sec_count, chk_count),
            )
    finally:
        conn.close()

    return {
        "db_path": str(db_path),
        "snapshot_revision": snap,
        "result_cards_indexed": cards_count,
        "sections_indexed": sec_count,
        "chunks_indexed": chk_count,
    }


def get_latest_snapshot(conn: sqlite3.Connection, requested: str | None = None) -> str:
    """Resolve snapshot revision strictly (Review Finding #2):
    - Use latest snapshot ONLY when `requested is None`.
    - When `requested` is provided, validate hex prefix (`^[0-9a-fA-F]{4,40}$`) so SQL LIKE wildcards
      (`%`, `_`) are rejected, and require a unique match (raising ValueError on 0 or >1 matches).
    """
    if requested is not None:
        req = requested.strip()
        if not re.fullmatch(r"[0-9a-fA-F]{4,40}", req):
            raise ValueError(
                f"Invalid snapshot revision prefix {requested!r}: must be 4..40 hexadecimal characters."
            )
        rows = conn.execute(
            "SELECT snapshot_revision FROM snapshots WHERE LOWER(snapshot_revision) LIKE LOWER(?) || '%' ORDER BY snapshot_revision ASC",
            (req,),
        ).fetchall()
        if not rows:
            raise ValueError(f"Unknown snapshot revision: {requested!r}")
        if len(rows) > 1:
            matches = [r[0] for r in rows]
            raise ValueError(f"Ambiguous snapshot prefix {requested!r} matches multiple snapshots: {matches}")
        return rows[0][0]

    row = conn.execute("SELECT snapshot_revision FROM snapshots ORDER BY ROWID DESC LIMIT 1").fetchone()
    if not row:
        raise ValueError("No snapshots indexed in database.")
    return row[0]


def cmd_get_result(db_path: Path, identifier: str, snapshot: str | None = None, follow_discharge: bool = True) -> dict:
    """Resolve an exact result ID (`DER-84`, `OWE-20`), code (`EXCHANGE-MATRIX-...`),
    or Lean theorem name (`three_window_frustrated_parity_obstruction`).
    """
    conn = sqlite3.connect(str(db_path))
    try:
        snap = get_latest_snapshot(conn, snapshot)

        # 1. Exact result_id match (case-insensitive)
        row = conn.execute(
            "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(result_id) = UPPER(?)",
            (snap, identifier.strip()),
        ).fetchone()

        matched_via = "result_id"
        if not row:
            # 2. Exact code match
            row = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(code) = UPPER(?)",
                (snap, identifier.strip()),
            ).fetchone()
            matched_via = "code"

        if not row:
            # 3. Exact Lean theorem name match
            trows = conn.execute(
                "SELECT result_id FROM claim_theorems WHERE snapshot_revision = ? AND theorem_name = ?",
                (snap, identifier.strip()),
            ).fetchall()
            if trows:
                rids = [r[0] for r in trows]
                row = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                    (snap, rids[0]),
                ).fetchone()
                matched_via = f"lean_theorem ({identifier} -> {', '.join(rids)})"

        if not row:
            return {"found": False, "query": identifier, "snapshot_revision": snap}

        card = json.loads(row[0])
        discharging_cards = []
        if follow_discharge and card.get("discharged_by"):
            for did in card["discharged_by"]:
                drow = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                    (snap, did),
                ).fetchone()
                if drow:
                    discharging_cards.append(json.loads(drow[0]))

        return {
            "found": True,
            "matched_via": matched_via,
            "snapshot_revision": snap,
            "result_card": card,
            "discharging_results": discharging_cards,
        }
    finally:
        conn.close()


def cmd_get_dependencies(db_path: Path, result_id: str, depth: int = 2, snapshot: str | None = None) -> dict:
    """Traverse incoming (`supplies_terms`, `derives`, `extends_to`, `motivates_bridge`)
    and outgoing dependencies + `discharged_by` links up to `depth`.
    """
    conn = sqlite3.connect(str(db_path))
    try:
        snap = get_latest_snapshot(conn, snapshot)

        visited = {result_id.upper()}
        frontier = [result_id.upper()]
        edges_traversed = []
        cards_found = {}

        for _ in range(depth):
            next_frontier = []
            for cur in frontier:
                row = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(result_id) = ?",
                    (snap, cur),
                ).fetchone()
                if not row:
                    continue
                c = json.loads(row[0])
                cards_found[c["result_id"]] = {
                    "result_id": c["result_id"],
                    "title": c["title"],
                    "bucket": c["bucket"],
                    "status_detail": c["status_detail"],
                    "effective_status": c["effective_status"],
                    "holds_on": c["holds_on"],
                    "discharged_by": c["discharged_by"],
                }
                for d in c.get("discharged_by", []):
                    edges_traversed.append({"from": d, "to": c["result_id"], "kind": "discharges"})
                    if d.upper() not in visited:
                        visited.add(d.upper())
                        next_frontier.append(d.upper())
                for inc in c.get("incoming_dependencies", []):
                    u = inc["from"]
                    edges_traversed.append({
                        "from": u,
                        "to": c["result_id"],
                        "kind": inc["kind"],
                        "note": inc.get("note", ""),
                    })
                    if u.upper() not in visited:
                        visited.add(u.upper())
                        next_frontier.append(u.upper())
            frontier = next_frontier

        for cur in frontier:
            row = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND UPPER(result_id) = ?",
                (snap, cur),
            ).fetchone()
            if row:
                c = json.loads(row[0])
                cards_found[c["result_id"]] = {
                    "result_id": c["result_id"],
                    "title": c["title"],
                    "bucket": c["bucket"],
                    "status_detail": c["status_detail"],
                    "effective_status": c["effective_status"],
                    "holds_on": c["holds_on"],
                    "discharged_by": c["discharged_by"],
                }

        return {
            "root_result_id": result_id,
            "snapshot_revision": snap,
            "depth": depth,
            "nodes": cards_found,
            "edges": edges_traversed,
        }
    finally:
        conn.close()


def term_cluster(db_path: Path, result_id: str, depth: int, snapshot: str | None, terms: list[str]) -> dict:
    if depth not in (1, 2):
        raise ValueError("Choose a term-cluster depth of 1 or 2")
    cone = cmd_get_dependencies(db_path, result_id, depth, snapshot)
    nodes = cone["nodes"]
    root_id = result_id.upper()
    if root_id not in nodes:
        raise ValueError(f"Unknown result: {result_id}")
    root_terms = set(nodes[root_id]["holds_on"])
    required = set(terms)
    if not required <= root_terms:
        raise ValueError(f"Terms absent from {root_id}: {sorted(required - root_terms)}")
    others = {rid: root_terms.intersection(node["holds_on"]) for rid, node in nodes.items() if rid != root_id}
    if not required:
        # Prefer the largest overlap with the root, then the group with the most members.
        overlaps = {frozenset(value) for value in others.values() if value}
        if overlaps:
            required = min(overlaps, key=lambda value: (
                -len(value), -sum(value <= overlap for overlap in others.values()), sorted(value)
            ))
    members = sorted(rid for rid, overlap in others.items() if required and required <= overlap)
    selected = [root_id, *members[:9]]
    shared = root_terms.intersection(*(set(nodes[rid]["holds_on"]) for rid in selected)) if members else set()
    card = cmd_get_result(db_path, root_id, cone["snapshot_revision"], follow_discharge=False)["result_card"]
    return {
        "snapshot_revision": cone["snapshot_revision"], "root_result_id": root_id, "depth": depth,
        "cone_node_count": len(nodes), "matching_node_count": len(members) + 1,
        "shared_terms": sorted(shared),
        "term_definitions": {term: card.get("holds_on_definitions", {}).get(term, []) for term in sorted(shared)},
        "nodes": [nodes[rid] for rid in selected],
        "edges": [edge for edge in cone["edges"] if edge["from"] in selected and edge["to"] in selected],
    }


def work_queue(card: dict) -> tuple[str, str] | None:
    state = card.get("evidence_state")
    if card.get("effective_status") in {"OPEN", "PRICED_OPEN"}:
        return "Q4", card["effective_status"]
    if not isinstance(state, dict):
        return None
    if state.get("missing_registered_rust_paths"):
        return "Q1", "missing_registered_rust_paths"
    if state.get("lean_source_present") and state.get("lean_receipt_present") is False:
        return "Q1", "lean_source_without_receipt"
    if state.get("gated_execution_summary") == "RECORDED_UNDER_PYTHON":
        return "Q2", "RECORDED_UNDER_PYTHON"
    if card.get("bucket") == "DERIVED" and not (state.get("lean_receipt_verified") and state.get("rust_current_receipt")):
        return "Q3", "derived_evidence_gap"
    return None


def cmd_work_queue(db_path: Path, snapshot: str | None, queue: str | None, limit: int) -> dict:
    if limit < 0:
        raise ValueError("Queue limit must be nonnegative")
    queues = {name: {"count": 0, "items": []} for name in ("Q1", "Q2", "Q3", "Q4")}
    unqueued = 0
    with closing(sqlite3.connect(str(db_path))) as conn:
        conn.execute("BEGIN")
        snap = get_latest_snapshot(conn, snapshot)
        rows = conn.execute("SELECT card_json FROM result_cards WHERE snapshot_revision = ? ORDER BY result_id", (snap,))
        for (raw,) in rows:
            card = json.loads(raw)
            assignment = work_queue(card)
            if assignment is None:
                unqueued += 1
                continue
            name, reason = assignment
            entry = queues[name]
            entry["count"] += 1
            if (queue is None or name == queue) and len(entry["items"]) < limit:
                entry["items"].append({"result_id": card["result_id"], "reason": reason})
    return {"snapshot_revision": snap, "unqueued": unqueued,
            "queues": queues if queue is None else {queue: queues[queue]}}


def cmd_embedding_delta(db_path: Path, previous: str, current: str | None, limit: int) -> dict:
    if limit < 0:
        raise ValueError("Embedding delta limit must be nonnegative")
    # One representative per distinct text across active sections and chunks.
    query = """
        SELECT embedding_text_sha256, min(record_id) FROM (
            SELECT embedding_text_sha256, section_id AS record_id FROM sections
            WHERE snapshot_revision = ? AND edition = 'active_codex' AND role != 'generated_index'
            UNION ALL
            SELECT embedding_text_sha256, chunk_id AS record_id FROM chunks
            WHERE snapshot_revision = ? AND edition = 'active_codex' AND role != 'generated_index'
        ) GROUP BY embedding_text_sha256 ORDER BY embedding_text_sha256
    """
    with closing(sqlite3.connect(str(db_path))) as conn:
        conn.execute("BEGIN")
        before = get_latest_snapshot(conn, previous)
        after = get_latest_snapshot(conn, current)
        known = {row[0] for row in conn.execute(query, (before, before))}
        total = new_count = 0
        items = []
        for digest, record_id in conn.execute(query, (after, after)):
            total += 1
            if digest not in known:
                new_count += 1
                if len(items) < limit:
                    items.append({"embedding_text_sha256": digest, "record_id": record_id})
    reused = total - new_count
    return {"previous_revision": before, "snapshot_revision": after, "active_unique_texts": total,
            "reused": reused, "new": new_count, "removed": len(known) - reused,
            "omitted_new": new_count - len(items), "items": items}


def cmd_check_card(db_path: Path, result_id: str, path: str, snapshot: str | None, repo_root: Path) -> dict:
    import export_vertex_ai_markdown as exporter

    rid = result_id.upper()
    with closing(sqlite3.connect(str(db_path))) as conn:
        snap = get_latest_snapshot(conn, snapshot)
        sections = conn.execute("""
            SELECT asserted_claims_json, heading_path_json, line_start, line_end, source_blob_sha256
            FROM sections WHERE snapshot_revision = ? AND source_path = ?
            AND edition = 'active_codex' AND role = 'derivation_text'
            ORDER BY line_start
        """, (snap, path))
        matches = [(start, end, digest) for claims, heading, start, end, digest in sections
                   if json.loads(claims) == [rid] and exporter.canonical_claim(json.loads(heading)) == rid]
    if len(matches) != 1:
        raise ValueError(f"Expected one active claim section for {rid} in {path}, found {len(matches)}")
    start, end, digest = matches[0]
    source = cmd_fetch_source(repo_root, path, snap, start, end)
    if source["source_blob_sha256"] != digest:
        raise ValueError(f"Indexed source digest differs for {path}")
    fields = exporter.card_fields({"body": source["text"]})
    if tuple(fields) != exporter.CARD_FIELDS:
        raise ValueError(f"Expected five leading fields in order for {rid}, found {fields}")
    return {"result_id": rid, "snapshot_revision": snap, "source_path": path, "line_span": [start, end],
            "source_blob_sha256": digest, "fields": fields}


def sanitize_fts_query(q: str) -> str:
    tokens = re.findall(r"[A-Za-z0-9_]+", q)
    if not tokens:
        return '""'
    stop = {
        "the", "a", "an", "of", "to", "in", "on", "for", "and", "or", "is", "are",
        "can", "our", "under", "with", "by", "from", "that", "this", "what", "when", "does", "do",
    }
    kept = [t for t in tokens if t.lower() not in stop] or tokens
    return " OR ".join(f'"{t}"' for t in kept[:16])


def cmd_search(
    db_path: Path,
    query: str,
    limit: int = 10,
    snapshot: str | None = None,
    include_historical: bool = False,
) -> dict:
    """Combined exact identifier + FTS5 BM25 ranked search over result cards and bounded chunks.
    Filters out generated index duplicates (`role == 'generated_index'`) and historical editions
    directly in the SQL query BEFORE applying limit (Review Finding #5).
    """
    conn = sqlite3.connect(str(db_path))
    try:
        snap = get_latest_snapshot(conn, snapshot)

        # 1. Exact ID / theorem matches
        exact_matches = []
        cand_tokens = re.findall(r"\b(?:DER|OWE|TFQ|IMG)[-_][0-9]{1,5}\b|\b[A-Za-z0-9_]{4,}\b", query)
        seen_exact = set()
        for tok in cand_tokens:
            norm_tok = tok.replace("_", "-") if re.match(r"^(?:DER|OWE|TFQ|IMG)_", tok, re.IGNORECASE) else tok
            res = cmd_get_result(db_path, norm_tok, snapshot=snap, follow_discharge=True)
            if res.get("found"):
                rid = res["result_card"]["result_id"]
                if rid not in seen_exact:
                    seen_exact.add(rid)
                    exact_matches.append(res)

        fts_q = sanitize_fts_query(query)

        # 2. FTS5 search over Result Cards
        card_hits = []
        for row in conn.execute(
            """
            SELECT result_id, bm25(fts_cards) AS score
            FROM fts_cards
            WHERE snapshot_revision = ? AND fts_cards MATCH ?
            ORDER BY score ASC
            LIMIT ?
            """,
            (snap, fts_q, limit * 2),
        ).fetchall():
            rid, score = row
            crow = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                (snap, rid),
            ).fetchone()
            if crow:
                c = json.loads(crow[0])
                card_hits.append({
                    "result_id": rid,
                    "bm25_score": score,
                    "code": c["code"],
                    "title": c["title"],
                    "bucket": c["bucket"],
                    "status_detail": c["status_detail"],
                    "effective_status": c["effective_status"],
                    "verification_types": c.get("verification_types", []),
                    "holds_on": c["holds_on"],
                    "discharged_by": c["discharged_by"],
                    "statement": c["statement"],
                    "lean_theorems": c["lean_theorems"][:10],
                    "rust_checks": c["rust_checks"],
                })

        # 3. FTS5 search over Chunks — join `chunks` and filter role/edition in SQL before collecting `limit` hits
        chunk_hits = []
        seen_chunk_shas = set()
        inc_hist_flag = 1 if include_historical else 0
        cursor = conn.execute(
            """
            SELECT
                fts_chunks.chunk_id,
                bm25(fts_chunks) AS score,
                chunks.chunk_json,
                chunks.embedding_text_sha256
            FROM fts_chunks
            JOIN chunks
              ON chunks.snapshot_revision = fts_chunks.snapshot_revision
             AND chunks.chunk_id = fts_chunks.chunk_id
            WHERE fts_chunks.snapshot_revision = ?
              AND fts_chunks MATCH ?
              AND chunks.role != 'generated_index'
              AND (? = 1 OR chunks.edition NOT IN ('tfqm_pinned', 'archive_snapshot', 'recovered_source'))
            ORDER BY score ASC
            """,
            (snap, fts_q, inc_hist_flag),
        )
        for row in cursor:
            _, score, cjson, emb_sha = row
            if emb_sha in seen_chunk_shas:
                continue
            seen_chunk_shas.add(emb_sha)
            ck = json.loads(cjson)
            chunk_hits.append({
                "chunk_id": ck["chunk_id"],
                "parent_section_id": ck["parent_section_id"],
                "bm25_score": score,
                "source_path": ck["source_path"],
                "line_span": ck["line_span"],
                "source_blob_sha256": ck.get("source_blob_sha256"),
                "source_category": ck["source_category"],
                "edition": ck["edition"],
                "role": ck["role"],
                "section_status": ck["section_status"],
                "asserted_claims": ck["asserted_claims"],
                "holds_on": ck["holds_on"],
                "claims_by_id": ck["claims_by_id"],
                "word_count": ck["word_count"],
                "embedding_text_sha256": ck["embedding_text_sha256"],
                "text": ck["text"],
            })
            if len(chunk_hits) >= limit:
                break

        return {
            "query": query,
            "fts_query": fts_q,
            "snapshot_revision": snap,
            "include_historical": include_historical,
            "exact_matches": exact_matches,
            "result_card_hits": card_hits[:limit],
            "chunk_hits": chunk_hits[:limit],
        }
    finally:
        conn.close()


def cmd_fetch_source(
    repo_root: Path,
    path: str,
    revision: str = "HEAD",
    start_line: int | None = None,
    end_line: int | None = None,
) -> dict:
    """Fetch exact source lines from Git at `revision:path`."""
    commit_sha = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}"], cwd=repo_root, text=True).strip()
    raw = subprocess.check_output(["git", "show", f"{commit_sha}:{path}"], cwd=repo_root)
    blob_sha256 = hashlib.sha256(raw).hexdigest()
    lines = raw.decode("utf-8", errors="replace").splitlines()
    s = 1 if start_line is None else start_line
    e = len(lines) if end_line is None else end_line
    if (start_line is not None or end_line is not None) and not 1 <= s <= e <= len(lines):
        raise ValueError(f"Requested span {s}..{e} outside {path} (1..{len(lines)})")
    excerpt = "\n".join(lines[s - 1 : e])
    return {
        "snapshot_revision": commit_sha,
        "path": path,
        "source_blob_sha256": blob_sha256,
        "line_span": [s, e],
        "total_lines": len(lines),
        "text": excerpt,
    }


def _warnings_for_card(c: dict) -> list[str]:
    """Generate honest missing-evidence warnings strictly from the card's `evidence_state`
    (Review Finding #1: never claim 'Lean 4 proof verified (None)' when lean_receipt_verified is False).
    """
    rid = c["result_id"]
    code = c.get("code", "")
    ev = c.get("evidence_state") or {}
    lean_verified = bool(ev.get("lean_receipt_verified"))
    rust_registered = bool(ev.get("rust_check_registered"))
    rust_current = bool(ev.get("rust_current_receipt"))
    missing_rust = ev.get("missing_registered_rust_paths") or []

    warnings = []
    if c["effective_status"] == "OPEN":
        warnings.append(
            f"{rid} ({code}): remains OPEN_PROOF_OBLIGATION on terms {c['holds_on']}; no formal proof or discharging node exists."
        )
    elif c["effective_status"] == "PRICED_OPEN":
        warnings.append(
            f"{rid} ({code}): remains PRICED_PROOF_OBLIGATION pricing terms {c['defines_terms'] or c['holds_on']}."
        )
    elif c["effective_status"] == "QUARANTINED_UNVERIFIED":
        warnings.append(
            f"{rid} ({code}): QUARANTINED ({c['status_detail']}); not replayed in active Lean/Rust kernel."
        )
    elif c["bucket"] == "DERIVED":
        if not lean_verified and not rust_current:
            warnings.append(
                f"{rid} ({code}): marked DERIVED ({c['status_detail']}) but has neither a verified Lean 4 receipt nor a current Rust execution receipt."
            )
        elif lean_verified and not rust_registered:
            warnings.append(
                f"{rid} ({code}): Lean 4 proof verified ({c.get('lean_module')}), but no native Rust check is registered."
            )
        elif lean_verified and rust_registered and not rust_current:
            warnings.append(
                f"{rid} ({code}): Lean 4 proof verified ({c.get('lean_module')}); Rust check registered but lacks a current execution receipt."
            )
        elif rust_current and not lean_verified:
            warnings.append(
                f"{rid} ({code}): current Rust execution receipt verified, but no verified Lean 4 proof receipt is present."
            )

    if missing_rust:
        warnings.append(
            f"{rid} ({code}): registered rust_checks path(s) missing from Git snapshot: {missing_rust}."
        )
    return warnings


def cmd_build_packet(
    db_path: Path,
    question: str,
    token_budget: int = 3000,
    snapshot: str | None = None,
    include_historical: bool = False,
) -> dict:
    """Assemble a bounded, source-pinned evidence packet strictly within `token_budget`
    (Review Finding #3):
    - Each result card and its required `holds_on` term definitions form an atomic applicability bundle.
    - Never allows the first card or first term definition to bypass `token_budget`.
    - Measures token usage against the serialized JSON packet (including envelope metadata, warnings,
      and dependencies) using the larger of the whitespace and UTF-8 size estimates.
    - If even the first applicability bundle cannot fit within `token_budget`, omits it and returns
      `budget_status: "INSUFFICIENT_CONTEXT_BUDGET"` with `estimated_tokens_used <= token_budget`.
    - Reports `COMPLETE_WITHIN_BUDGET` ONLY when `len(omitted_by_budget) == 0` AND `estimated_tokens_used <= token_budget`.
    """
    conn = sqlite3.connect(str(db_path))
    try:
        snap = get_latest_snapshot(conn, snapshot)
        search_res = cmd_search(db_path, question, limit=8, snapshot=snap, include_historical=include_historical)

        candidate_cards = []
        seen_rids = set()

        def enqueue_card(c: dict, reason: str):
            rid = c["result_id"]
            if rid not in seen_rids:
                seen_rids.add(rid)
                candidate_cards.append((c, reason))

        # 1. Exact matches + their discharging results
        for em in search_res["exact_matches"]:
            c = em["result_card"]
            enqueue_card(c, f"exact_match ({em['matched_via']})")
        for em in search_res["exact_matches"]:
            for dc in em.get("discharging_results", []):
                enqueue_card(dc, f"discharges {em['result_card']['result_id']}")

        # 2. Top BM25 card hits + their discharging results
        for h in search_res["result_card_hits"][:6]:
            crow = conn.execute(
                "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                (snap, h["result_id"]),
            ).fetchone()
            if crow:
                c = json.loads(crow[0])
                enqueue_card(c, f"fts_card_hit (bm25={h['bm25_score']:.2f})")
                for did in c.get("discharged_by", []):
                    drow = conn.execute(
                        "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                        (snap, did),
                    ).fetchone()
                    if drow:
                        enqueue_card(json.loads(drow[0]), f"discharges {c['result_id']}")

        # 3. Also pull asserted claims from top chunk hits so their terms are always included
        for ch in search_res["chunk_hits"][:5]:
            for cid in ch.get("asserted_claims", []):
                crow = conn.execute(
                    "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                    (snap, cid),
                ).fetchone()
                if crow:
                    c = json.loads(crow[0])
                    enqueue_card(c, f"asserted_in_chunk ({ch['chunk_id']})")
                    for did in c.get("discharged_by", []):
                        drow = conn.execute(
                            "SELECT card_json FROM result_cards WHERE snapshot_revision = ? AND result_id = ?",
                            (snap, did),
                        ).fetchone()
                        if drow:
                            enqueue_card(json.loads(drow[0]), f"discharges {c['result_id']}")

        exact_ids_only = bool(search_res["exact_matches"]) and all(
            re.fullmatch(r"(?:DER|OWE|TFQ|IMG)[-_]\d{1,5}", token, re.IGNORECASE)
            for token in question.split()
        )
        if exact_ids_only:
            candidate_cards = [(card, reason) for card, reason in candidate_cards
                               if reason.startswith(("exact_match", "discharges "))]
        requested_docs = {path for match in search_res["exact_matches"] for path in match["result_card"].get("doc_refs", [])}
        requested_ids = {match["result_card"]["result_id"] for match in search_res["exact_matches"]}
        included_cards = []
        included_terms = {}
        included_dependencies = []
        included_passages = []
        omitted_by_budget = []
        omitted_count = 0
        missing_evidence_warnings = []
        minimum_required_tokens_for_first_bundle = None

        def render_packet(
            cards_list: list,
            terms_dict: dict,
            deps_list: list,
            passages_list: list,
            warnings_list: list,
            omitted_list: list,
            status_str: str,
            est_toks: int,
        ) -> dict:
            pkt = {
                "question": question,
                "snapshot_revision": snap,
                "token_budget": token_budget,
                "token_estimate_method": TOKEN_ESTIMATE_METHOD,
                "estimated_tokens_used": est_toks,
                "budget_status": status_str,
                "included_result_cards": cards_list,
                "included_term_definitions": terms_dict,
                "included_dependencies": deps_list,
                "included_passages": passages_list,
                "missing_evidence_warnings": warnings_list,
                "omitted_count": omitted_count,
                "omitted_by_budget": omitted_list,
            }
            if minimum_required_tokens_for_first_bundle is not None:
                pkt["minimum_required_tokens_for_first_bundle"] = minimum_required_tokens_for_first_bundle
            return pkt

        def packet_tokens(
            cards_list: list,
            terms_dict: dict,
            deps_list: list,
            passages_list: list,
            warnings_list: list,
            omitted_list: list,
        ) -> int:
            # Reserve 35 tokens for any future omitted_by_budget summary entries so final packet never overflows token_budget
            draft = render_packet(
                cards_list,
                terms_dict,
                deps_list,
                passages_list,
                warnings_list,
                omitted_list,
                "PARTIAL_BUDGET_TRUNCATED",
                token_budget,
            )
            return packet_wire_size(draft)

        # Pack atomic applicability bundles (result_card + all its required holds_on term definitions + warnings + dependencies)
        for c, reason in candidate_cards:
            rid = c["result_id"]
            card_warnings = _warnings_for_card(c)
            new_warnings = list(missing_evidence_warnings)
            for w in card_warnings:
                if w not in new_warnings:
                    new_warnings.append(w)

            compact_card = {
                "result_id": rid,
                "claim_version": c.get("claim_version", snap),
                "inclusion_reason": reason,
                "code": c["code"],
                "title": c["title"],
                "bucket": c["bucket"],
                "status_detail": c["status_detail"],
                "effective_status": c["effective_status"],
                "verification_types": c.get("verification_types", []),
                "tripartite_classification": c.get("tripartite_classification", "UNCLASSIFIED"),
                "human_reviewed": c.get("human_reviewed", False),
                "statement": c["statement"],
                "holds_on": c["holds_on"],
                "defines_terms": c["defines_terms"],
                "discharged_by": c["discharged_by"],
                "inference_steps": c.get("inference_steps", []),
                "motivation_links": c.get("motivation_links", []),
                "lean_module": c["lean_module"],
                "lean_file": c["lean_file"],
                "lean_theorems": c["lean_theorems"][:12],
                "lean_receipt": c["lean_receipt"],
                "rust_checks": c["rust_checks"],
                "verification_mode": c["verification_mode"],
                "receipt_binding_scope": c["receipt_binding_scope"],
                "evidence_state": {key: c.get("evidence_state", {}).get(key) for key in (
                    "lean_source_present", "lean_receipt_present", "lean_receipt_verified",
                    "missing_registered_rust_paths", "gated_execution_summary", "rust_current_receipt",
                )},
                "source_spans": c.get("source_spans", []),
                "negative_witnesses": c.get("negative_witnesses", []),
                "counterexamples_and_excluded_scope": c["counterexamples_and_excluded_scope"],
            }

            new_terms = dict(included_terms)
            for t, defs in c.get("holds_on_definitions", {}).items():
                if t not in new_terms:
                    new_terms[t] = defs

            new_deps = list(included_dependencies)
            for inc in c.get("incoming_dependencies", [])[:6]:
                dep_entry = {"from": inc["from"], "to": rid, "kind": inc["kind"], "note": inc.get("note", "")}
                if dep_entry not in new_deps:
                    new_deps.append(dep_entry)

            new_cards = included_cards + [compact_card]
            cand_total_toks = packet_tokens(
                new_cards,
                new_terms,
                new_deps,
                included_passages,
                new_warnings,
                omitted_by_budget,
            )

            budget_headroom = 12
            if reason.startswith("exact_match") and cand_total_toks + budget_headroom > token_budget:
                # Keep the full claim and every supplier statement. Drop repeated metadata first.
                compact_card = {key: compact_card[key] for key in (
                    "result_id", "title", "bucket", "effective_status", "statement", "holds_on",
                    "discharged_by", "evidence_state", "counterexamples_and_excluded_scope",
                    "negative_witnesses", "source_spans", "lean_file", "lean_receipt", "rust_checks",
                )}
                compact_card["source_spans"] = compact_card["source_spans"][:1]
                compact_card["packet_detail"] = "claim_terms_and_typed_links"
                new_terms = dict(included_terms)
                for term, definitions in c.get("holds_on_definitions", {}).items():
                    if term in new_terms:
                        continue
                    suppliers = []
                    for definition in definitions:
                        supplier = {"supplier_id": definition["supplier_id"],
                                    "status_detail": definition.get("status_detail", "")}
                        if definition["supplier_id"] == rid and definition.get("statement") == c["statement"]:
                            supplier["statement_from_result"] = rid
                        else:
                            supplier["statement"] = definition.get("statement", "")
                        suppliers.append(supplier)
                    new_terms[term] = suppliers
                new_deps = list(included_dependencies)
                basis = (link for link in c.get("incoming_dependencies", [])
                         if link["kind"] in {"supplies_terms", "derives", "extends_to", "discharges"})
                for link in list(basis)[:6]:
                    entry = {"from": link["from"], "to": rid, "kind": link["kind"]}
                    if entry not in new_deps:
                        new_deps.append(entry)
                new_cards = included_cards + [compact_card]
                cand_total_toks = packet_tokens(new_cards, new_terms, new_deps, included_passages,
                                                new_warnings, omitted_by_budget)

            bundle_only_toks = estimate_tokens(
                json.dumps(
                    {
                        "card": compact_card,
                        "required_terms": {
                            t: new_terms.get(t, [])
                            for t in c.get("holds_on", [])
                        },
                    },
                    ensure_ascii=False,
                )
            )

            if cand_total_toks + budget_headroom <= token_budget:
                included_cards = new_cards
                included_terms = new_terms
                included_dependencies = new_deps
                missing_evidence_warnings = new_warnings
            else:
                if not included_cards and minimum_required_tokens_for_first_bundle is None:
                    minimum_required_tokens_for_first_bundle = cand_total_toks
                omitted_count += 1
                omit_entry = {
                    "kind": "applicability_bundle",
                    "id": rid,
                    "reason": reason,
                    "estimated_bundle_tokens": bundle_only_toks,
                    "holds_on": c["holds_on"],
                }
                cand_omitted = omitted_by_budget + [omit_entry]
                # Only append the omitted_by_budget entry and new_warnings if doing so keeps total tokens <= token_budget
                if packet_tokens(
                    included_cards,
                    included_terms,
                    included_dependencies,
                    included_passages,
                    new_warnings,
                    cand_omitted,
                ) <= token_budget:
                    omitted_by_budget = cand_omitted
                    missing_evidence_warnings = new_warnings
                elif not omitted_by_budget:
                    brief = [{"kind": "applicability_bundle", "id": rid}]
                    if packet_tokens(included_cards, included_terms, included_dependencies, included_passages,
                                     missing_evidence_warnings, brief) <= token_budget:
                        omitted_by_budget = brief

        # 4. Pack top source passages when budget permits
        seen_sections = set()
        for ch in search_res["chunk_hits"]:
            if exact_ids_only and ch["source_path"] not in requested_docs and not requested_ids.intersection(ch["asserted_claims"]):
                continue
            psec_id = ch["parent_section_id"]
            if psec_id in seen_sections:
                continue
            srow = conn.execute(
                "SELECT section_json FROM sections WHERE snapshot_revision = ? AND section_id = ?",
                (snap, psec_id),
            ).fetchone()
            parent_sec = json.loads(srow[0]) if srow else None

            if parent_sec:
                p_toks = estimate_tokens(parent_sec["text"])
                cand_passages = included_passages + [{
                    "passage_kind": "expanded_parent_section",
                    "section_id": psec_id,
                    "selected_via_chunk_id": ch["chunk_id"],
                    "source_path": parent_sec["source_path"],
                    "line_span": parent_sec["line_span"],
                    "source_blob_sha256": parent_sec["source_blob_sha256"],
                    "edition": parent_sec["edition"],
                    "section_status": parent_sec["section_status"],
                    "asserted_claims": parent_sec["asserted_claims"],
                    "holds_on": parent_sec["holds_on"],
                    "estimated_tokens": p_toks,
                    "text": parent_sec["text"],
                }]
                if packet_tokens(
                    included_cards,
                    included_terms,
                    included_dependencies,
                    cand_passages,
                    missing_evidence_warnings,
                    omitted_by_budget,
                ) + 25 <= token_budget:
                    seen_sections.add(psec_id)
                    included_passages = cand_passages
                    continue

            c_toks = estimate_tokens(ch["text"])
            cand_passages = included_passages + [{
                "passage_kind": "bounded_chunk",
                "chunk_id": ch["chunk_id"],
                "parent_section_id": psec_id,
                "source_path": ch["source_path"],
                "line_span": ch["line_span"],
                "source_blob_sha256": ch["source_blob_sha256"],
                "edition": ch["edition"],
                "section_status": ch["section_status"],
                "asserted_claims": ch["asserted_claims"],
                "holds_on": ch["holds_on"],
                "estimated_tokens": c_toks,
                "text": ch["text"],
            }]
            if packet_tokens(
                included_cards,
                included_terms,
                included_dependencies,
                cand_passages,
                missing_evidence_warnings,
                omitted_by_budget,
            ) + 25 <= token_budget:
                seen_sections.add(psec_id)
                included_passages = cand_passages
            else:
                omitted_count += 1
                omit_p = {
                    "kind": "passage",
                    "id": ch["chunk_id"],
                    "parent_section_id": psec_id,
                    "source_path": ch["source_path"],
                    "estimated_tokens": c_toks,
                    "holds_on": ch["holds_on"],
                }
                cand_omitted = omitted_by_budget + [omit_p]
                if packet_tokens(
                    included_cards,
                    included_terms,
                    included_dependencies,
                    included_passages,
                    missing_evidence_warnings,
                    cand_omitted,
                ) <= token_budget:
                    omitted_by_budget = cand_omitted


        # Compute final serialized token estimate and budget_status
        prelim_status = (
            "INSUFFICIENT_CONTEXT_BUDGET"
            if (omitted_count and not included_cards)
            else ("PARTIAL_BUDGET_TRUNCATED" if omitted_count else "COMPLETE_WITHIN_BUDGET")
        )
        final_pkt = render_packet(
            included_cards,
            included_terms,
            included_dependencies,
            included_passages,
            missing_evidence_warnings,
            omitted_by_budget,
            prelim_status,
            0,
        )
        final_tokens = packet_wire_size(final_pkt)

        # Guarantee estimated_tokens_used <= token_budget by trimming excess omitted_by_budget / passages if needed
        while final_tokens > token_budget and omitted_by_budget:
            omitted_by_budget.pop()
            final_pkt = render_packet(
                included_cards,
                included_terms,
                included_dependencies,
                included_passages,
                missing_evidence_warnings,
                omitted_by_budget,
                prelim_status,
                0,
            )
            final_tokens = packet_wire_size(final_pkt)

        while final_tokens > token_budget and included_passages:
            p_dropped = included_passages.pop()
            omitted_count += 1
            if not omitted_by_budget:
                omitted_by_budget.append({
                    "kind": "passage",
                    "id": p_dropped.get("chunk_id") or p_dropped.get("section_id"),
                    "estimated_tokens": p_dropped.get("estimated_tokens", 0),
                })
            prelim_status = "PARTIAL_BUDGET_TRUNCATED" if included_cards else "INSUFFICIENT_CONTEXT_BUDGET"
            final_pkt = render_packet(
                included_cards,
                included_terms,
                included_dependencies,
                included_passages,
                missing_evidence_warnings,
                omitted_by_budget,
                prelim_status,
                0,
            )
            final_tokens = packet_wire_size(final_pkt)

        if final_tokens > token_budget:
            final_pkt = render_packet([], {}, [], [], [], [], "INSUFFICIENT_CONTEXT_BUDGET", 0)
            final_tokens = packet_wire_size(final_pkt)
            if final_tokens > token_budget:
                raise ValueError(f"Packet envelope requires at least {final_tokens} estimated tokens")
            prelim_status = "INSUFFICIENT_CONTEXT_BUDGET"

        final_pkt["budget_status"] = prelim_status
        final_pkt["estimated_tokens_used"] = final_tokens
        return final_pkt
    finally:
        conn.close()


def cmd_openai_inventory(store_ids: list[str], allow_openai: bool) -> dict:
    """Optional OpenAI vector store inventory adapter with strict zero-budget guard."""
    api_key = os.environ.get("OPENAI_API_KEY", "").strip()
    if not allow_openai or not api_key:
        return {
            "status": "PAUSED_ZERO_BUDGET_GUARD",
            "reason": (
                "External OpenAI vector store calls are disabled by default in zero-budget mode "
                "(requires --allow-openai and OPENAI_API_KEY). Local SQLite + FTS5 memory is active at $0."
            ),
            "configured_vector_store_ids": store_ids,
        }

    stores_out = []
    for sid in store_ids:
        req = urllib.request.Request(
            f"https://api.openai.com/v1/vector_stores/{sid}",
            headers={"Authorization": f"Bearer {api_key}", "OpenAI-Beta": "assistants=v2"},
        )
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                stores_out.append({
                    "id": data.get("id", sid),
                    "name": data.get("name"),
                    "status": data.get("status"),
                    "usage_bytes": data.get("usage_bytes"),
                    "file_counts": data.get("file_counts"),
                    "expires_after": data.get("expires_after"),
                })
        except urllib.error.URLError as e:
            stores_out.append({"id": sid, "error": str(e)})
    return {"status": "OK", "vector_stores": stores_out}


def cmd_openai_search(query: str, store_ids: list[str], max_num_results: int, allow_openai: bool) -> dict:
    """Optional OpenAI Vector Store direct `vector_stores.search` adapter with strict zero-budget guard."""
    api_key = os.environ.get("OPENAI_API_KEY", "").strip()
    if not allow_openai or not api_key:
        return {
            "status": "PAUSED_ZERO_BUDGET_GUARD",
            "query": query,
            "reason": (
                "External OpenAI vector_stores.search calls are disabled by default in zero-budget mode "
                "(requires --allow-openai and OPENAI_API_KEY). Local SQLite + FTS5 memory is active at $0."
            ),
            "configured_vector_store_ids": store_ids,
        }

    results_by_store = []
    for sid in store_ids:
        payload = json.dumps({
            "query": query,
            "max_num_results": max_num_results,
            "rewrite_query": False,
        }).encode("utf-8")
        req = urllib.request.Request(
            f"https://api.openai.com/v1/vector_stores/{sid}/search",
            data=payload,
            method="POST",
            headers={
                "Authorization": f"Bearer {api_key}",
                "Content-Type": "application/json",
                "OpenAI-Beta": "assistants=v2",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                results_by_store.append({
                    "vector_store_id": sid,
                    "hits": data.get("data", []),
                })
        except urllib.error.URLError as e:
            results_by_store.append({"vector_store_id": sid, "error": str(e)})
    return {"status": "OK", "query": query, "results_by_store": results_by_store}


def main():
    default_db = Path(__file__).resolve().parents[2] / "build" / "omega_memory_export" / "omega_memory.sqlite3"
    parser = argparse.ArgumentParser(description="Omega Codex Free Local Research Memory (SQLite + FTS5 + Packet Builder)")
    parser.add_argument(
        "--db",
        default=str(default_db),
        help="Path to SQLite research memory database (defaults to <repo_root>/build/omega_memory_export/omega_memory.sqlite3)",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser("build-db", help="Ingest exported JSONL files into SQLite + FTS5 database")
    p_build.add_argument("--export-dir", required=True, help="Directory containing export_summary.json and JSONL files")

    p_get = sub.add_parser("get-result", help="Lookup an exact claim ID, code, or Lean theorem name")
    p_get.add_argument("identifier", help="Claim ID (e.g. OWE-20, DER-84), code, or Lean theorem name")
    p_get.add_argument("--snapshot", default=None, help="Optional snapshot commit prefix")

    p_dep = sub.add_parser("get-dependencies", help="Traverse typed dependencies and discharge links")
    p_dep.add_argument("result_id", help="Root claim ID (e.g. OWE-20, DER-9128)")
    p_dep.add_argument("--depth", type=int, default=2, help="Traversal depth (default: 2)")
    p_dep.add_argument("--snapshot", default=None, help="Optional snapshot commit prefix")

    p_dep.add_argument("--term-cluster", action="store_true", help="Select up to ten claims with shared terms")
    p_dep.add_argument("--term", action="append", default=[], help="Require this root term in every selected claim")

    p_queue = sub.add_parser("work-queue", help="Route indexed evidence into four research queues")
    p_queue.add_argument("--queue", choices=("Q1", "Q2", "Q3", "Q4"))
    p_queue.add_argument("--snapshot")
    p_queue.add_argument("--limit", type=int, default=10, help="Maximum sample per queue (0 gives counts)")

    p_delta = sub.add_parser("embedding-delta", help="Compare active text hashes between indexed snapshots")
    p_delta.add_argument("--from-snapshot", required=True)
    p_delta.add_argument("--snapshot", help="Target snapshot (defaults to the latest indexed)")
    p_delta.add_argument("--limit", type=int, default=25, help="Maximum distinct new hashes to print")

    p_card = sub.add_parser("check-card", help="Check the five fields of one active claim section")
    p_card.add_argument("result_id")
    p_card.add_argument("path", help="Repository-relative path of the touched active Markdown")
    p_card.add_argument("--snapshot")

    p_search = sub.add_parser("search", help="Search result cards and bounded chunks via exact lookup + FTS5 BM25")
    p_search.add_argument("query", help="Search query or theorem/claim question")
    p_search.add_argument("--limit", type=int, default=8, help="Max hits per category")
    p_search.add_argument("--snapshot", default=None, help="Optional snapshot commit prefix")
    p_search.add_argument("--include-historical", action="store_true", help="Include tfqm_pinned and historical archive chunks")

    p_fetch = sub.add_parser("fetch-source", help="Fetch exact source lines from Git at snapshot revision")
    p_fetch.add_argument("path", help="Repository-relative file path")
    p_fetch.add_argument("--revision", default="HEAD", help="Git revision (default: HEAD)")
    p_fetch.add_argument("--start-line", type=int, default=None)
    p_fetch.add_argument("--end-line", type=int, default=None)

    p_pkt = sub.add_parser("build-packet", help="Assemble a bounded, source-pinned evidence packet for a research question")
    p_pkt.add_argument("question", help="Research question or target claim/theorem")
    p_pkt.add_argument("--token-budget", type=int, default=3000, help="Local packet budget, up to 4000 estimated tokens (default: 3000)")
    p_pkt.add_argument("--snapshot", default=None, help="Optional snapshot commit prefix")
    p_pkt.add_argument("--include-historical", action="store_true", help="Include historical archive passages")

    p_oai = sub.add_parser("openai-inventory", help="Inventory configured OpenAI vector stores (guarded by --allow-openai)")
    p_oai.add_argument("--stores", nargs="*", default=DEFAULT_OPENAI_STORES)
    p_oai.add_argument("--allow-openai", action="store_true", help="Explicitly permit external OpenAI API call")

    p_oai_s = sub.add_parser("openai-search", help="Direct OpenAI vector_stores.search query (guarded by --allow-openai)")
    p_oai_s.add_argument("query", help="Search query")
    p_oai_s.add_argument("--stores", nargs="*", default=DEFAULT_OPENAI_STORES)
    p_oai_s.add_argument("--limit", type=int, default=5, help="Max results per vector store")
    p_oai_s.add_argument("--allow-openai", action="store_true", help="Explicitly permit external OpenAI API call")

    args = parser.parse_args()
    db_path = Path(args.db).resolve()

    if args.cmd == "build-db":
        res = cmd_build_db(Path(args.export_dir).resolve(), db_path)
    elif args.cmd == "get-result":
        res = cmd_get_result(db_path, args.identifier, snapshot=args.snapshot)
    elif args.cmd == "get-dependencies":
        if args.term_cluster or args.term:
            res = term_cluster(db_path, args.result_id, args.depth, args.snapshot, args.term)
        else:
            res = cmd_get_dependencies(db_path, args.result_id, depth=args.depth, snapshot=args.snapshot)
    elif args.cmd == "work-queue":
        res = cmd_work_queue(db_path, args.snapshot, args.queue, args.limit)
    elif args.cmd == "embedding-delta":
        res = cmd_embedding_delta(db_path, args.from_snapshot, args.snapshot, args.limit)
    elif args.cmd == "check-card":
        res = cmd_check_card(db_path, args.result_id, args.path, args.snapshot, Path(__file__).resolve().parents[2])
    elif args.cmd == "search":
        res = cmd_search(db_path, args.query, limit=args.limit, snapshot=args.snapshot, include_historical=args.include_historical)
    elif args.cmd == "fetch-source":
        repo_root = Path(__file__).resolve().parents[2]
        res = cmd_fetch_source(repo_root, args.path, revision=args.revision, start_line=args.start_line, end_line=args.end_line)
    elif args.cmd == "build-packet":
        if not 0 < args.token_budget <= 4000:
            parser.error("build-packet requires a positive budget of at most 4000 estimated tokens")
        res = cmd_build_packet(db_path, args.question, token_budget=args.token_budget, snapshot=args.snapshot, include_historical=args.include_historical)
    elif args.cmd == "openai-inventory":
        res = cmd_openai_inventory(args.stores, args.allow_openai)
    elif args.cmd == "openai-search":
        res = cmd_openai_search(args.query, args.stores, args.limit, args.allow_openai)
    else:
        raise ValueError(f"Unknown command: {args.cmd}")

    print(json.dumps(res, indent=None if args.cmd == "build-packet" else 2, ensure_ascii=False))


if __name__ == "__main__":
    main()
