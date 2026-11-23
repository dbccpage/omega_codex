#!/usr/bin/env python3
"""Offline disposable SQLite FTS5 index and query CLI for Rust governance records."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import sqlite3
import subprocess
import sys
import tempfile
import tomllib
from typing import Any

try:
    import yaml
except ImportError:  # pragma: no cover
    yaml = None

GATE_ORDER = ("G1", "G2", "G3", "G4", "G5")
L4_PLUS_GRADES = {"D", "C", "B", "A", "A+"}


def _parse_structured_text(raw: str) -> dict[str, Any]:
    """Parse JSON (possibly preceded by `#` comment lines) or legacy YAML into a dict."""
    lines = raw.splitlines()
    idx = 0
    while idx < len(lines):
        stripped = lines[idx].strip()
        if not stripped or stripped.startswith("#"):
            idx += 1
            continue
        break
    body = "\n".join(lines[idx:]).lstrip()
    if not body:
        return {}
    if body.startswith("{"):
        parsed = json.loads(body)
        return parsed if isinstance(parsed, dict) else {}
    if yaml is not None:
        parsed = yaml.safe_load(raw)
        return parsed if isinstance(parsed, dict) else {}
    return {}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def default_db_path(repo: pathlib.Path) -> pathlib.Path:
    return repo / ".cache/rust_governance_records.sqlite3"


def git_head_state(repo: pathlib.Path) -> tuple[str, str]:
    try:
        head = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        tree = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD^{tree}"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        return head, tree
    except Exception:
        return "NO_GIT", "NO_TREE"


def compute_records_fingerprint(repo: pathlib.Path) -> str:
    """Fast deterministic digest over governance record paths & byte digests."""
    h = hashlib.sha256()
    candidates: list[pathlib.Path] = []
    for base in (
        repo / "governance/rust/records",
        repo / "governance/rust/retired",
        repo / "governance/rust/history/history_ledger.jsonl",
    ):
        if base.is_file():
            candidates.append(base)
        elif base.is_dir():
            candidates.extend(sorted(p for p in base.rglob("*") if p.is_file()))
    rust_root = repo / "code/rust"
    if rust_root.is_dir():
        candidates.extend(sorted(rust_root.rglob("*.contract.score.yaml")))
        candidates.extend(sorted(rust_root.rglob("*.doc.yaml")))
    seen: set[pathlib.Path] = set()
    for p in sorted(candidates):
        if p in seen:
            continue
        seen.add(p)
        rel = p.relative_to(repo).as_posix().encode("utf-8")
        h.update(rel + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def _crate_lookup(repo: pathlib.Path):
    dirs: list[tuple[str, str]] = []
    rust_root = repo / "code/rust"
    if rust_root.is_dir():
        for cm in sorted(rust_root.rglob("Cargo.toml")):
            if cm.relative_to(rust_root).as_posix() == "Cargo.toml":
                continue
            try:
                t = tomllib.loads(cm.read_text(encoding="utf-8"))
                pkg = t.get("package", {}).get("name") or cm.parent.name
            except Exception:
                pkg = cm.parent.name
            dirs.append((cm.parent.relative_to(repo).as_posix(), pkg))
    dirs.sort(key=lambda x: len(x[0]), reverse=True)

    def lookup(rel: str) -> str:
        for pref, pkg in dirs:
            if rel.startswith(pref + "/"):
                return pkg
        return "<unowned>"

    return lookup


def _extract_doc_text(doc_path: pathlib.Path | None) -> tuple[str | None, str]:
    if doc_path is None or not doc_path.is_file():
        return None, ""
    raw = doc_path.read_text(encoding="utf-8", errors="replace")
    return doc_path.as_posix(), raw[:4000]


def _parse_record_file(
    repo: pathlib.Path, scope: str, rec_path: pathlib.Path, source_override: str | None = None
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    raw_b = rec_path.read_bytes()
    doc = json.loads(raw_b)  # fail closed on malformed JSON
    rec_rel = rec_path.relative_to(repo).as_posix()
    src_rel = source_override or doc.get("artifact") or ""
    contract = doc.get("contract") or {}
    bound_sha = (contract.get("artifact") or {}).get("sha256") or contract.get("source_sha256")

    sh = doc.get("scoring_history") or []
    ch = doc.get("contract_history") or []
    tier = "UNSCORED"
    level = None
    comp_grade = None
    is_complete = False
    meets_l4d = False
    missing_gates = list(GATE_ORDER)
    open_findings: list[str] = []
    basis_parts: list[str] = []

    if sh:
        last_score = _parse_structured_text(sh[-1].get("raw_utf8") or "")
        gates = last_score.get("gates") or {}
        missing_gates = [g for g in GATE_ORDER if gates.get(g) is None]
        is_complete = bool(last_score.get("is_complete"))
        level = last_score.get("level")
        comp_grade = last_score.get("composite_grade")
        tok = last_score.get("score_token")
        tier = tok if (is_complete and tok) else f"INCOMPLETE({level or 'UNSET'})"
        meets_l4d = bool(is_complete and level in ("L4", "L5") and comp_grade in L4_PLUS_GRADES)
        for item in last_score.get("open_higher_grade_findings") or []:
            if isinstance(item, str):
                open_findings.append(item)
        if last_score.get("level_basis"):
            basis_parts.append(str(last_score["level_basis"]))
        for g, text in (last_score.get("basis") or {}).items():
            if text:
                basis_parts.append(f"{g}: {text}")

    hist_rows: list[dict[str, Any]] = []
    for kind, lst in (("contract", ch), ("scoring", sh)):
        for seq, e in enumerate(lst):
            eraw = e.get("raw_utf8") or ""
            ed = _parse_structured_text(eraw)
            etier = ""
            if kind == "scoring":
                etier = str(ed.get("score_token") or ed.get("level") or "")
            art_val = ed.get("artifact")
            art_path = art_val.get("path") if isinstance(art_val, dict) else (art_val or "")
            summary_val = ed.get("level_basis") or art_path or ed.get("subject") or ""
            hist_rows.append(
                {
                    "kind": kind,
                    "seq": seq,
                    "entry_sha256": e.get("sha256") or sha256_bytes(eraw.encode("utf-8")),
                    "entry_bytes": e.get("bytes") or len(eraw.encode("utf-8")),
                    "evaluation_timestamp": str(ed.get("evaluation_timestamp") or ""),
                    "tier": etier,
                    "assessor": str(ed.get("assessor") or ed.get("reviewer") or ""),
                    "summary": str(summary_val),
                }
            )

    doc_file: pathlib.Path | None = None
    cand_doc = rec_path.parent / "record.doc.yaml"
    if cand_doc.is_file():
        doc_file = cand_doc
    else:
        leg_doc = repo / f"{src_rel}.doc.yaml"
        if src_rel and leg_doc.is_file():
            doc_file = leg_doc
    doc_rel = doc_file.relative_to(repo).as_posix() if doc_file and doc_file.is_file() else None
    _, doc_summary = _extract_doc_text(doc_file)

    row = {
        "scope": scope,
        "record_path": rec_rel,
        "source_path": src_rel,
        "record_sha256": sha256_bytes(raw_b),
        "schema_version": str(doc.get("schema_version") or ""),
        "authority_effect": str(doc.get("AuthorityEffect") or ""),
        "tier": tier,
        "level": level or "",
        "composite_grade": comp_grade or "",
        "is_complete": int(is_complete),
        "meets_l4d": int(meets_l4d),
        "missing_gates": ",".join(missing_gates) or "NONE",
        "bound_sha256": bound_sha or "",
        "contract_history_count": len(ch),
        "scoring_history_count": len(sh),
        "doc_path": doc_rel or "",
        "doc_summary": doc_summary,
        "open_findings": "\n".join(open_findings),
        "basis_text": "\n".join(basis_parts),
    }
    return row, hist_rows


def build_index(repo: pathlib.Path, db_path: pathlib.Path) -> dict[str, Any]:
    """Deterministically rebuild the SQLite FTS5 index atomically."""
    find_crate = _crate_lookup(repo)
    records_data: list[tuple[dict[str, Any], list[dict[str, Any]]]] = []
    active_by_src: dict[str, dict[str, Any]] = {}

    records_root = repo / "governance/rust/records"
    if records_root.is_dir():
        for rec_file in sorted(records_root.rglob("record.contract.score.yaml")):
            src_rel = f"code/rust/{rec_file.parent.relative_to(records_root).as_posix()}"
            row, hrows = _parse_record_file(repo, "active_canonical", rec_file, source_override=src_rel)
            records_data.append((row, hrows))
            active_by_src[src_rel] = row

    rust_root = repo / "code/rust"
    if rust_root.is_dir():
        for rec_file in sorted(rust_root.rglob("*.contract.score.yaml")):
            row, hrows = _parse_record_file(repo, "active_legacy", rec_file)
            records_data.append((row, hrows))
            if row["source_path"] and row["source_path"] not in active_by_src:
                active_by_src[row["source_path"]] = row

    retired_root = repo / "governance/rust/retired"
    if retired_root.is_dir():
        for rec_file in sorted(retired_root.rglob("*.contract.score.yaml")):
            row, hrows = _parse_record_file(repo, "retired", rec_file)
            records_data.append((row, hrows))

    # Load consolidated history ledger
    cons_rows: list[dict[str, Any]] = []
    hist_jsonl = repo / "governance/rust/history/history_ledger.jsonl"
    if hist_jsonl.is_file():
        for line in hist_jsonl.read_text(encoding="utf-8").splitlines():
            if line.strip():
                cons_rows.append(json.loads(line))

    # Scan live Rust sources
    source_rows: list[tuple[str, str, str, int, str, int, int, str]] = []
    if rust_root.is_dir():
        for rs_file in sorted(rust_root.rglob("*.rs")):
            if "target" in rs_file.parts:
                continue
            src_rel = rs_file.relative_to(repo).as_posix()
            actual_sha = sha256_bytes(rs_file.read_bytes())
            act = active_by_src.get(src_rel)
            if act:
                b_st = "OK" if act["bound_sha256"] == actual_sha else "STALE_HASH"
                source_rows.append(
                    (
                        src_rel,
                        actual_sha,
                        find_crate(src_rel),
                        1,
                        act["tier"],
                        act["is_complete"],
                        act["meets_l4d"],
                        b_st,
                    )
                )
            else:
                source_rows.append(
                    (src_rel, actual_sha, find_crate(src_rel), 0, "UNTRACKED", 0, 0, "MISSING_RECORD")
                )

    db_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".idx_", suffix=".sqlite3.tmp", dir=str(db_path.parent))
    os.close(fd)
    tmp_path = pathlib.Path(tmp_name)
    try:
        conn = sqlite3.connect(str(tmp_path))
        cur = conn.cursor()
        cur.executescript(
            """
            CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE sources (
                source_path TEXT PRIMARY KEY,
                sha256 TEXT NOT NULL,
                crate TEXT NOT NULL,
                has_active_record INTEGER NOT NULL,
                tier TEXT NOT NULL,
                is_complete INTEGER NOT NULL,
                meets_l4d INTEGER NOT NULL,
                binding_status TEXT NOT NULL
            );
            CREATE TABLE records (
                id INTEGER PRIMARY KEY,
                scope TEXT NOT NULL,
                record_path TEXT UNIQUE NOT NULL,
                source_path TEXT NOT NULL,
                record_sha256 TEXT NOT NULL,
                schema_version TEXT NOT NULL,
                authority_effect TEXT NOT NULL,
                tier TEXT NOT NULL,
                level TEXT NOT NULL,
                composite_grade TEXT NOT NULL,
                is_complete INTEGER NOT NULL,
                meets_l4d INTEGER NOT NULL,
                missing_gates TEXT NOT NULL,
                bound_sha256 TEXT NOT NULL,
                contract_history_count INTEGER NOT NULL,
                scoring_history_count INTEGER NOT NULL,
                doc_path TEXT NOT NULL,
                doc_summary TEXT NOT NULL,
                open_findings TEXT NOT NULL,
                basis_text TEXT NOT NULL
            );
            CREATE TABLE history_entries (
                id INTEGER PRIMARY KEY,
                record_id INTEGER NOT NULL,
                kind TEXT NOT NULL,
                seq INTEGER NOT NULL,
                entry_sha256 TEXT NOT NULL,
                entry_bytes INTEGER NOT NULL,
                evaluation_timestamp TEXT NOT NULL,
                tier TEXT NOT NULL,
                assessor TEXT NOT NULL,
                summary TEXT NOT NULL
            );
            CREATE TABLE consolidated_history (
                id INTEGER PRIMARY KEY,
                origin_repo TEXT NOT NULL,
                kind TEXT NOT NULL,
                origin_path TEXT NOT NULL,
                subject_path TEXT NOT NULL,
                source_sha256 TEXT NOT NULL,
                record_sha256 TEXT NOT NULL,
                tier TEXT NOT NULL,
                is_complete INTEGER NOT NULL,
                is_terminal INTEGER NOT NULL
            );
            CREATE VIRTUAL TABLE records_fts USING fts5(
                source_path, record_path, tier, missing_gates, open_findings, basis_text, doc_summary
            );
            """
        )

        cur.executemany(
            "INSERT INTO sources VALUES (?, ?, ?, ?, ?, ?, ?, ?)", source_rows
        )
        for row, hrows in records_data:
            cur.execute(
                """INSERT INTO records (
                    scope, record_path, source_path, record_sha256, schema_version,
                    authority_effect, tier, level, composite_grade, is_complete, meets_l4d,
                    missing_gates, bound_sha256, contract_history_count, scoring_history_count,
                    doc_path, doc_summary, open_findings, basis_text
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                (
                    row["scope"],
                    row["record_path"],
                    row["source_path"],
                    row["record_sha256"],
                    row["schema_version"],
                    row["authority_effect"],
                    row["tier"],
                    row["level"],
                    row["composite_grade"],
                    row["is_complete"],
                    row["meets_l4d"],
                    row["missing_gates"],
                    row["bound_sha256"],
                    row["contract_history_count"],
                    row["scoring_history_count"],
                    row["doc_path"],
                    row["doc_summary"],
                    row["open_findings"],
                    row["basis_text"],
                ),
            )
            rid = cur.lastrowid
            cur.execute(
                "INSERT INTO records_fts VALUES (?, ?, ?, ?, ?, ?, ?)",
                (
                    row["source_path"],
                    row["record_path"],
                    row["tier"],
                    row["missing_gates"],
                    row["open_findings"],
                    row["basis_text"],
                    row["doc_summary"],
                ),
            )
            for h in hrows:
                cur.execute(
                    """INSERT INTO history_entries (
                        record_id, kind, seq, entry_sha256, entry_bytes,
                        evaluation_timestamp, tier, assessor, summary
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    (
                        rid,
                        h["kind"],
                        h["seq"],
                        h["entry_sha256"],
                        h["entry_bytes"],
                        h["evaluation_timestamp"],
                        h["tier"],
                        h["assessor"],
                        h["summary"],
                    ),
                )

        cur.executemany(
            """INSERT INTO consolidated_history (
                origin_repo, kind, origin_path, subject_path, source_sha256,
                record_sha256, tier, is_complete, is_terminal
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)""",
            [
                (
                    str(c.get("origin_repo") or ""),
                    str(c.get("kind") or ""),
                    str(c.get("origin_path") or ""),
                    str(c.get("subject_path") or ""),
                    str(c.get("source_sha256") or ""),
                    str(c.get("record_sha256") or ""),
                    str(c.get("tier") or ""),
                    int(bool(c.get("is_complete"))),
                    int(bool(c.get("is_terminal"))),
                )
                for c in cons_rows
            ],
        )

        git_head, git_tree = git_head_state(repo)
        fp = compute_records_fingerprint(repo)
        meta_items = [
            ("git_head", git_head),
            ("git_tree", git_tree),
            ("records_fingerprint", fp),
            ("built_at_utc", datetime.datetime.now(datetime.timezone.utc).isoformat()),
            ("indexed_records", str(len(records_data))),
            ("indexed_sources", str(len(source_rows))),
            ("consolidated_history_rows", str(len(cons_rows))),
        ]
        cur.executemany("INSERT INTO meta VALUES (?, ?)", meta_items)
        conn.commit()
        conn.close()
        os.replace(tmp_path, db_path)
    except Exception:
        try:
            if tmp_path.exists():
                tmp_path.unlink()
        except OSError:
            pass
        raise

    return {
        "db_path": db_path.relative_to(repo).as_posix() if db_path.is_relative_to(repo) else str(db_path),
        "git_head": git_head,
        "git_tree": git_tree,
        "indexed_records": len(records_data),
        "indexed_sources": len(source_rows),
        "consolidated_history_rows": len(cons_rows),
    }


def open_verified_db(
    repo: pathlib.Path, db_path: pathlib.Path, allow_stale: bool
) -> sqlite3.Connection:
    if not db_path.is_file():
        raise RuntimeError(f"Index not built at {db_path}. Run `index_records.py build` first.")
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    conn.row_factory = sqlite3.Row
    meta = {r["key"]: r["value"] for r in conn.execute("SELECT key, value FROM meta")}
    if not allow_stale:
        head, tree = git_head_state(repo)
        fp = compute_records_fingerprint(repo)
        if meta.get("git_head") != head or meta.get("git_tree") != tree or meta.get("records_fingerprint") != fp:
            conn.close()
            raise RuntimeError(
                f"Stale SQLite index (db HEAD={meta.get('git_head','')[:9]} live HEAD={head[:9]}); rebuild with `index_records.py build` or pass --allow-stale."
            )
    return conn


def cmd_show(conn: sqlite3.Connection, query: str) -> dict[str, Any]:
    rows = conn.execute(
        """SELECT scope, record_path, source_path, tier, is_complete, meets_l4d,
                  missing_gates, bound_sha256, contract_history_count, scoring_history_count,
                  doc_path, open_findings, basis_text
           FROM records
           WHERE source_path = ? OR record_path = ? OR source_path LIKE ? OR record_path LIKE ?
           ORDER BY scope, record_path LIMIT 10""",
        (query, query, f"%{query}", f"%{query}%"),
    ).fetchall()
    src_rows = conn.execute(
        "SELECT * FROM sources WHERE source_path = ? OR source_path LIKE ? LIMIT 10",
        (query, f"%{query}"),
    ).fetchall()
    return {
        "query": query,
        "records": [dict(r) for r in rows],
        "sources": [dict(s) for s in src_rows],
    }


def cmd_history(conn: sqlite3.Connection, query: str) -> dict[str, Any]:
    rec_rows = conn.execute(
        """SELECT id, scope, record_path, source_path FROM records
           WHERE source_path = ? OR record_path = ? OR source_path LIKE ?
           ORDER BY id LIMIT 10""",
        (query, query, f"%{query}"),
    ).fetchall()
    hist_out = []
    for r in rec_rows:
        entries = conn.execute(
            """SELECT kind, seq, entry_sha256, entry_bytes, evaluation_timestamp, tier, assessor, summary
               FROM history_entries WHERE record_id = ? ORDER BY kind, seq""",
            (r["id"],),
        ).fetchall()
        hist_out.append(
            {
                "scope": r["scope"],
                "record_path": r["record_path"],
                "source_path": r["source_path"],
                "entries": [dict(e) for e in entries],
            }
        )
    cons = conn.execute(
        """SELECT origin_repo, kind, origin_path, subject_path, tier, is_complete, is_terminal, record_sha256
           FROM consolidated_history WHERE subject_path = ? OR subject_path LIKE ? OR origin_path LIKE ? LIMIT 25""",
        (query, f"%{query}", f"%{query}%"),
    ).fetchall()
    return {
        "query": query,
        "record_histories": hist_out,
        "consolidated_lineage": [dict(c) for c in cons],
    }


def cmd_search(conn: sqlite3.Connection, fts_query: str, limit: int) -> dict[str, Any]:
    rows = conn.execute(
        """SELECT source_path, record_path, tier, missing_gates,
                  snippet(records_fts, 5, '[', ']', '...', 16) AS basis_snippet
           FROM records_fts WHERE records_fts MATCH ? LIMIT ?""",
        (fts_query, limit),
    ).fetchall()
    return {"query": fts_query, "hits": [dict(r) for r in rows]}


def cmd_gaps(
    conn: sqlite3.Connection, crate: str | None, limit: int, only_stale: bool
) -> dict[str, Any]:
    clauses = []
    params: list[Any] = []
    if crate:
        clauses.append("crate = ?")
        params.append(crate)
    if only_stale:
        clauses.append("binding_status = 'STALE_HASH'")
    else:
        clauses.append("(meets_l4d = 0 OR binding_status != 'OK')")
    where = " WHERE " + " AND ".join(clauses)
    total = conn.execute(f"SELECT COUNT(*) FROM sources{where}", params).fetchone()[0]
    counts = conn.execute(
        "SELECT binding_status, COUNT(*) AS n FROM sources GROUP BY binding_status ORDER BY n DESC"
    ).fetchall()
    rows = conn.execute(
        f"SELECT source_path, crate, tier, binding_status FROM sources{where} ORDER BY source_path LIMIT ?",
        [*params, limit],
    ).fetchall()
    return {
        "total_matching_gaps": total,
        "binding_summary": [dict(c) for c in counts],
        "sample": [dict(r) for r in rows],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        default=str(pathlib.Path(__file__).resolve().parents[2]),
        help="Repository root",
    )
    parser.add_argument("--db", default=None)
    parser.add_argument("--allow-stale", action="store_true")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("build")
    p_show = sub.add_parser("show")
    p_show.add_argument("path")

    p_hist = sub.add_parser("history")
    p_hist.add_argument("path")

    p_search = sub.add_parser("search")
    p_search.add_argument("query")
    p_search.add_argument("--limit", type=int, default=20)

    p_gaps = sub.add_parser("gaps")
    p_gaps.add_argument("--crate", default=None)
    p_gaps.add_argument("--limit", type=int, default=25)
    p_gaps.add_argument("--only-stale", action="store_true")

    args = parser.parse_args()
    repo = pathlib.Path(args.root).resolve()
    db_path = pathlib.Path(args.db).resolve() if args.db else default_db_path(repo)

    if args.cmd == "build":
        res = build_index(repo, db_path)
        print(json.dumps(res, indent=2))
        return 0

    try:
        conn = open_verified_db(repo, db_path, allow_stale=args.allow_stale)
    except RuntimeError as exc:
        print(json.dumps({"error": str(exc)}), file=sys.stderr)
        return 2

    try:
        if args.cmd == "show":
            out = cmd_show(conn, args.path)
        elif args.cmd == "history":
            out = cmd_history(conn, args.path)
        elif args.cmd == "search":
            out = cmd_search(conn, args.query, args.limit)
        elif args.cmd == "gaps":
            out = cmd_gaps(conn, args.crate, args.limit, args.only_stale)
        else:
            return 2
        print(json.dumps(out, indent=2))
        return 0
    finally:
        conn.close()


if __name__ == "__main__":
    sys.exit(main())
