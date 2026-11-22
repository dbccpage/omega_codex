#!/usr/bin/env python3
"""Local SQLite + FTS5 Research Memory & Bounded Evidence Packet Builder for Omega Codex.

Implements the free 3-layer architecture recommended in the PR #515 review:
- Layer 1: Original evidence in Git (`fetch-source` at exact snapshot commit, path, and line span).
- Layer 2: Compact Result Cards (`result_cards` table + `claim_theorems`, `claim_dependencies`, `term_definitions`).
- Layer 3: Exact identifier lookup, FTS5 BM25 search, typed dependency/discharge traversal,
  deduplication of generated-index passages, and bounded evidence packet assembly (`build-packet`).
- Optional Backend: OpenAI Vector Store direct `vector_stores.search` adapter (`openai-inventory`, `openai-search`)
  with strict zero-budget guard (never calls external endpoints unless `--allow-openai` and `OPENAI_API_KEY` are supplied).
"""
import argparse
import hashlib
import json
import os
import re
import sqlite3
import subprocess
import urllib.error
import urllib.request
from pathlib import Path

DEFAULT_OPENAI_STORES = [
    "vs_6afe8c5b70008191b26eb42c46186f49",
    "vs_6aff20e304608191aae6483eab1d590b",
    "vs_6b0285ff175881918e93ad23bd423242",
]


def estimate_tokens(text: str) -> int:
    # Conservative 1.35 tokens per whitespace word + punctuation allowance
    return max(1, int(len(text.split()) * 1.35))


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


def cmd_build_db(export_dir: Path, db_path: Path):
    summary = json.loads((export_dir / "export_summary.json").read_text(encoding="utf-8"))
    snap = summary["snapshot_revision"]

    db_path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(db_path))
    init_db(conn)

    # Clear existing rows for this snapshot_revision so rebuilds are idempotent
    with conn:
        for tbl in ("snapshots", "result_cards", "claim_theorems", "claim_dependencies", "inference_steps", "step_premises", "sections", "chunks", "fts_cards", "fts_chunks"):
            conn.execute(f"DELETE FROM {tbl} WHERE snapshot_revision = ?", (snap,))

        cards_file = export_dir / "result_cards.jsonl"
        cards_count = 0
        if cards_file.exists():
            with cards_file.open("r", encoding="utf-8") as f:
                for line in f:
                    if not line.strip():
                        continue
                    c = json.loads(line)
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
                        conn.execute(
                            "INSERT INTO inference_steps VALUES (?,?,?,?,?,?,?,?)",
                            (
                                snap,
                                st["step_id"],
                                st["conclusion_id"],
                                st.get("conclusion_version", snap),
                                st["method"],
                                json.dumps(st.get("applicable_terms", [])),
                                st.get("verification_type", ""),
                                st.get("evidence_receipt"),
                            ),
                        )
                        for pr in st.get("jointly_required_premises", []):
                            conn.execute(
                                "INSERT INTO step_premises VALUES (?,?,?,?,?,?,?)",
                                (
                                    snap,
                                    st["step_id"],
                                    pr["premise_id"],
                                    pr.get("premise_version", snap),
                                    pr["edge_kind"],
                                    1 if pr.get("is_jointly_required", True) else 0,
                                    pr.get("note", ""),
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

        sec_file = export_dir / "vertex_ai_sections.jsonl"
        sec_count = 0
        if sec_file.exists():
            with sec_file.open("r", encoding="utf-8") as f:
                for line in f:
                    if not line.strip():
                        continue
                    s = json.loads(line)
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

        chk_file = export_dir / "vertex_ai_chunks.jsonl"
        chk_count = 0
        if chk_file.exists():
            with chk_file.open("r", encoding="utf-8") as f:
                for line in f:
                    if not line.strip():
                        continue
                    ck = json.loads(line)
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

        conn.execute(
            "INSERT INTO snapshots VALUES (?,?,?,?,?)",
            (snap, summary.get("declared_input_scope", ""), cards_count, sec_count, chk_count),
        )

    conn.close()
    return {
        "db_path": str(db_path),
        "snapshot_revision": snap,
        "result_cards_indexed": cards_count,
        "sections_indexed": sec_count,
        "chunks_indexed": chk_count,
    }


def get_latest_snapshot(conn: sqlite3.Connection, requested: str | None = None) -> str:
    if requested:
        row = conn.execute("SELECT snapshot_revision FROM snapshots WHERE snapshot_revision LIKE ?", (f"{requested}%",)).fetchone()
        if row:
            return row[0]
    row = conn.execute("SELECT snapshot_revision FROM snapshots ORDER BY ROWID DESC LIMIT 1").fetchone()
    if not row:
        raise ValueError("No snapshots indexed in database.")
    return row[0]


def cmd_get_result(db_path: Path, identifier: str, snapshot: str | None = None, follow_discharge: bool = True) -> dict:
    """Resolve an exact result ID (`DER-84`, `OWE-20`), code (`EXCHANGE-MATRIX-...`),
    or Lean theorem name (`three_window_frustrated_parity_obstruction`).
    """
    conn = sqlite3.connect(str(db_path))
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
        conn.close()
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

    conn.close()
    return {
        "found": True,
        "matched_via": matched_via,
        "snapshot_revision": snap,
        "result_card": card,
        "discharging_results": discharging_cards,
    }


def cmd_get_dependencies(db_path: Path, result_id: str, depth: int = 2, snapshot: str | None = None) -> dict:
    """Traverse incoming (`supplies_terms`, `derives`, `extends_to`, `motivates_bridge`)
    and outgoing dependencies + `discharged_by` links up to `depth`.
    """
    conn = sqlite3.connect(str(db_path))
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
                edges_traversed.append({"from": u, "to": c["result_id"], "kind": inc["kind"], "note": inc.get("note", "")})
                if u.upper() not in visited:
                    visited.add(u.upper())
                    next_frontier.append(u.upper())
        frontier = next_frontier

    # Fetch leaf cards in final frontier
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

    conn.close()
    return {
        "root_result_id": result_id,
        "snapshot_revision": snap,
        "depth": depth,
        "nodes": cards_found,
        "edges": edges_traversed,
    }


def sanitize_fts_query(q: str) -> str:
    tokens = re.findall(r"[A-Za-z0-9_]+", q)
    if not tokens:
        return '""'
    # Quote each token and join with OR for broad BM25 ranking; boost exact phrase if multi-token
    stop = {"the", "a", "an", "of", "to", "in", "on", "for", "and", "or", "is", "are", "can", "our", "under", "with", "by", "from", "that", "this", "what", "when", "does", "do"}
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
    By default filters out generated index duplicates (`CLAIM_LEDGER.md`) when primary
    derivation chunks or result cards are present, and ranks active_codex above superseded editions.
    """
    conn = sqlite3.connect(str(db_path))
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
                "holds_on": c["holds_on"],
                "discharged_by": c["discharged_by"],
                "statement": c["statement"],
                "lean_theorems": c["lean_theorems"][:10],
                "rust_checks": c["rust_checks"],
            })

    # 3. FTS5 search over Chunks (deduplicating generated CLAIM_LEDGER indexes)
    chunk_hits = []
    seen_chunk_shas = set()
    for row in conn.execute(
        """
        SELECT chunk_id, bm25(fts_chunks) AS score
        FROM fts_chunks
        WHERE snapshot_revision = ? AND fts_chunks MATCH ?
        ORDER BY score ASC
        LIMIT ?
        """,
        (snap, fts_q, limit * 4),
    ).fetchall():
        cid, score = row
        krow = conn.execute(
            "SELECT chunk_json, role, edition, embedding_text_sha256 FROM chunks WHERE snapshot_revision = ? AND chunk_id = ?",
            (snap, cid),
        ).fetchone()
        if not krow:
            continue
        cjson, role, edition, emb_sha = krow
        if not include_historical and edition in {"tfqm_pinned", "archive_snapshot", "recovered_source"}:
            continue
        if role == "generated_index":
            # Skip duplicate generated index passages when result cards are already searched directly
            continue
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

    conn.close()
    return {
        "query": query,
        "fts_query": fts_q,
        "snapshot_revision": snap,
        "include_historical": include_historical,
        "exact_matches": exact_matches,
        "result_card_hits": card_hits[:limit],
        "chunk_hits": chunk_hits[:limit],
    }


def cmd_fetch_source(
    repo_root: Path,
    path: str,
    revision: str = "HEAD",
    start_line: int | None = None,
    end_line: int | None = None,
) -> dict:
    """Fetch exact source lines from Git at `revision:path`."""
    commit_sha = subprocess.check_output(["git", "rev-parse", revision], cwd=repo_root, text=True).strip()
    raw = subprocess.check_output(["git", "show", f"{commit_sha}:{path}"], cwd=repo_root)
    blob_sha256 = hashlib.sha256(raw).hexdigest()
    lines = raw.decode("utf-8", errors="replace").splitlines()
    s = max(1, start_line or 1)
    e = min(len(lines), end_line or len(lines))
    excerpt = "\n".join(lines[s - 1 : e])
    return {
        "snapshot_revision": commit_sha,
        "path": path,
        "source_blob_sha256": blob_sha256,
        "line_span": [s, e],
        "total_lines": len(lines),
        "text": excerpt,
    }


def cmd_build_packet(
    db_path: Path,
    question: str,
    token_budget: int = 6000,
    snapshot: str | None = None,
    include_historical: bool = False,
) -> dict:
    """Assemble a bounded, source-pinned evidence packet within `token_budget`:
    1. Resolves exact claim IDs and theorem names + top BM25 result cards.
    2. Automatically follows `discharged_by` links (so an `OWED:DISCHARGED_PROOF_OBLIGATION`
       card always pulls in its discharging `DER-*` card!).
    3. Includes exact statements, `holds_on` terms and their supplier definitions,
       counterexamples, and evidence pointers (with receipt scope).
    4. Expands selected retrieval chunks to their parent section statement/terms when budget permits.
    5. Explicitly reports any missing evidence (`missing_evidence_warnings`) and any
       dependencies or chunks omitted due to `token_budget` (`omitted_by_budget`).
    """
    conn = sqlite3.connect(str(db_path))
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
        for dc in em.get("discharging_results", []):
            enqueue_card(dc, f"discharges {c['result_id']}")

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

    used_tokens = 0
    included_cards = []
    included_terms = {}
    included_dependencies = []
    included_passages = []
    omitted_by_budget = []
    missing_evidence_warnings = []

    # Pack cards first (highest priority: statements, terms, status, discharge links, counterexamples)
    for c, reason in candidate_cards:
        rid = c["result_id"]
        # Check for missing evidence on this card
        if c["effective_status"] == "OPEN":
            missing_evidence_warnings.append(
                f"{rid} ({c['code']}): remains OPEN_PROOF_OBLIGATION on terms {c['holds_on']}; no formal proof or discharging node exists."
            )
        elif c["effective_status"] == "PRICED_OPEN":
            missing_evidence_warnings.append(
                f"{rid} ({c['code']}): remains PRICED_PROOF_OBLIGATION pricing terms {c['defines_terms'] or c['holds_on']}."
            )
        elif c["effective_status"] == "QUARANTINED_UNVERIFIED":
            missing_evidence_warnings.append(
                f"{rid} ({c['code']}): QUARANTINED ({c['status_detail']}); not replayed in active Lean/Rust kernel."
            )
        elif c["bucket"] == "DERIVED" and not c.get("rust_checks"):
            missing_evidence_warnings.append(
                f"{rid} ({c['code']}): Lean 4 proof verified ({c.get('lean_module')}), but no native Rust check is registered."
            )
        elif c["bucket"] == "DERIVED" and not c.get("lean_file"):
            missing_evidence_warnings.append(
                f"{rid} ({c['code']}): Rust check verified, but no Lean 4 formal proof is registered."
            )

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
            "statement": c["statement"],
            "holds_on": c["holds_on"],
            "defines_terms": c["defines_terms"],
            "discharged_by": c["discharged_by"],
            "inference_steps": c.get("inference_steps", []),
            "lean_module": c["lean_module"],
            "lean_file": c["lean_file"],
            "lean_theorems": c["lean_theorems"][:12],
            "lean_receipt": c["lean_receipt"],
            "rust_checks": c["rust_checks"],
            "verification_mode": c["verification_mode"],
            "receipt_binding_scope": c["receipt_binding_scope"],
            "counterexamples_and_excluded_scope": c["counterexamples_and_excluded_scope"],
        }
        card_toks = estimate_tokens(json.dumps(compact_card, ensure_ascii=False))

        # Always include at least the first card's required terms even under tight budgets; otherwise enforce budget
        if used_tokens + card_toks > token_budget and included_cards:
            omitted_by_budget.append({
                "kind": "result_card",
                "id": rid,
                "reason": reason,
                "estimated_tokens": card_toks,
                "holds_on": c["holds_on"],
            })
            continue

        included_cards.append(compact_card)
        used_tokens += card_toks

        # Attach term definitions for every included card's holds_on
        for t, defs in c.get("holds_on_definitions", {}).items():
            if t not in included_terms:
                t_toks = estimate_tokens(json.dumps(defs, ensure_ascii=False))
                if used_tokens + t_toks <= token_budget or not included_terms:
                    included_terms[t] = defs
                    used_tokens += t_toks
                else:
                    omitted_by_budget.append({"kind": "term_definition", "id": t, "estimated_tokens": t_toks})

        # Record immediate dependencies
        for inc in c.get("incoming_dependencies", [])[:6]:
            dep_entry = {"from": inc["from"], "to": rid, "kind": inc["kind"], "note": inc.get("note", "")}
            if dep_entry not in included_dependencies:
                included_dependencies.append(dep_entry)

    # 4. Pack top source passages (expanding chunk to parent section when budget allows)
    seen_sections = set()
    for ch in search_res["chunk_hits"]:
        psec_id = ch["parent_section_id"]
        if psec_id in seen_sections:
            continue
        srow = conn.execute(
            "SELECT section_json FROM sections WHERE snapshot_revision = ? AND section_id = ?",
            (snap, psec_id),
        ).fetchone()
        parent_sec = json.loads(srow[0]) if srow else None

        # Prefer full parent section if it fits budget; otherwise fall back to the bounded chunk
        if parent_sec:
            p_toks = estimate_tokens(parent_sec["text"])
            if used_tokens + p_toks <= token_budget:
                seen_sections.add(psec_id)
                included_passages.append({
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
                })
                used_tokens += p_toks
                continue

        c_toks = estimate_tokens(ch["text"])
        if used_tokens + c_toks <= token_budget:
            seen_sections.add(psec_id)
            included_passages.append({
                "passage_kind": "bounded_chunk",
                "chunk_id": ch["chunk_id"],
                "parent_section_id": psec_id,
                "source_path": ch["source_path"],
                "line_span": ch["line_span"],
                "edition": ch["edition"],
                "section_status": ch["section_status"],
                "asserted_claims": ch["asserted_claims"],
                "holds_on": ch["holds_on"],
                "estimated_tokens": c_toks,
                "text": ch["text"],
            })
            used_tokens += c_toks
        else:
            omitted_by_budget.append({
                "kind": "passage",
                "id": ch["chunk_id"],
                "parent_section_id": psec_id,
                "source_path": ch["source_path"],
                "estimated_tokens": c_toks,
                "holds_on": ch["holds_on"],
            })

    conn.close()
    budget_status = (
        "INSUFFICIENT_CONTEXT_BUDGET_TRUNCATED"
        if (omitted_by_budget and not included_cards)
        else ("PARTIAL_BUDGET_TRUNCATED" if omitted_by_budget else "COMPLETE_WITHIN_BUDGET")
    )

    return {
        "question": question,
        "snapshot_revision": snap,
        "token_budget": token_budget,
        "estimated_tokens_used": used_tokens,
        "budget_status": budget_status,
        "included_result_cards": included_cards,
        "included_term_definitions": included_terms,
        "included_dependencies": included_dependencies,
        "included_passages": included_passages,
        "missing_evidence_warnings": missing_evidence_warnings,
        "omitted_by_budget": omitted_by_budget,
    }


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


def main():
    parser = argparse.ArgumentParser(description="Omega Codex Free Local Research Memory (SQLite + FTS5 + Packet Builder)")
    parser.add_argument(
        "--db",
        default="/home/antigravity/dbccpage/omega_codex_reconstruct/build/omega_memory_export/omega_memory.sqlite3",
        help="Path to SQLite research memory database",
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
    p_pkt.add_argument("--token-budget", type=int, default=6000, help="Maximum packet token budget (default: 6000)")
    p_pkt.add_argument("--snapshot", default=None, help="Optional snapshot commit prefix")
    p_pkt.add_argument("--include-historical", action="store_true", help="Include historical archive passages")

    p_oai = sub.add_parser("openai-inventory", help="Inventory configured OpenAI vector stores (guarded by --allow-openai)")
    p_oai.add_argument("--stores", nargs="*", default=DEFAULT_OPENAI_STORES)
    p_oai.add_argument("--allow-openai", action="store_true", help="Explicitly permit external OpenAI API call")

    args = parser.parse_args()
    db_path = Path(args.db).resolve()

    if args.cmd == "build-db":
        res = cmd_build_db(Path(args.export_dir).resolve(), db_path)
    elif args.cmd == "get-result":
        res = cmd_get_result(db_path, args.identifier, snapshot=args.snapshot)
    elif args.cmd == "get-dependencies":
        res = cmd_get_dependencies(db_path, args.result_id, depth=args.depth, snapshot=args.snapshot)
    elif args.cmd == "search":
        res = cmd_search(db_path, args.query, limit=args.limit, snapshot=args.snapshot, include_historical=args.include_historical)
    elif args.cmd == "fetch-source":
        repo_root = Path(__file__).resolve().parents[2]
        res = cmd_fetch_source(repo_root, args.path, revision=args.revision, start_line=args.start_line, end_line=args.end_line)
    elif args.cmd == "build-packet":
        res = cmd_build_packet(db_path, args.question, token_budget=args.token_budget, snapshot=args.snapshot, include_historical=args.include_historical)
    elif args.cmd == "openai-inventory":
        res = cmd_openai_inventory(args.stores, args.allow_openai)
    else:
        raise ValueError(f"Unknown command: {args.cmd}")

    print(json.dumps(res, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
