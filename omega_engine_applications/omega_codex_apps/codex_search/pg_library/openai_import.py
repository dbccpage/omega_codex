"""Resumable, SHA-deduplicated OpenAI Vector Store exporter into PostgreSQL `omega_library_old`."""

from __future__ import annotations

import hashlib
import http.client
import json
import random
import sys
import threading
import time
import urllib.parse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from .ingest import (
    _B64_IMAGE_RE,
    _connect,
    _flush_ingest_batch,
    _infer_title,
    _sha256_text,
    apply_library_schema,
    chunk_text_words,
    classify_source_bytes,
)

DEFAULT_OPENAI_STORE_IDS = (
    "vs_6afe8c5b70008191b26eb42c46186f49",
    "vs_6aff20e304608191aae6483eab1d590b",
    "vs_6b0285ff175881918e93ad23bd423242",
)
_THREAD_LOCAL = threading.local()


def _get_https_conn() -> http.client.HTTPSConnection:
    conn = getattr(_THREAD_LOCAL, "openai_conn", None)
    if conn is None:
        conn = http.client.HTTPSConnection("api.openai.com", timeout=30)
        _THREAD_LOCAL.openai_conn = conn
    return conn


def _reset_https_conn() -> None:
    conn = getattr(_THREAD_LOCAL, "openai_conn", None)
    if conn is not None:
        try:
            conn.close()
        except OSError:
            pass
        _THREAD_LOCAL.openai_conn = None


def openai_get_json(path: str, api_key: str, *, max_retries: int = 6) -> dict[str, Any]:
    """Perform a resilient GET against api.openai.com with persistent HTTPS + backoff."""
    headers = {
        "Authorization": f"Bearer {api_key}",
        "OpenAI-Beta": "assistants=v2",
        "Accept": "application/json",
    }
    for attempt in range(max_retries):
        try:
            conn = _get_https_conn()
            conn.request("GET", f"/v1{path}", headers=headers)
            resp = conn.getresponse()
            raw = resp.read()
            if resp.status == 200:
                return json.loads(raw.decode("utf-8"))
            body_preview = raw.decode("utf-8", errors="replace")[:260]
            if resp.status == 429 or resp.status >= 500:
                retry_after_raw = resp.getheader("Retry-After")
                retry_after = float(retry_after_raw) if retry_after_raw and retry_after_raw.replace(".", "", 1).isdigit() else 0.0
                if attempt + 1 >= max_retries:
                    raise RuntimeError(f"OpenAI HTTP {resp.status} for {path}: {body_preview}")
                sleep_s = max(retry_after, min(30.0, 0.5 * (2**attempt)) + random.uniform(0.05, 0.35))
                time.sleep(sleep_s)
                continue
            raise RuntimeError(f"OpenAI HTTP {resp.status} for {path}: {body_preview}")
        except (http.client.HTTPException, OSError, TimeoutError, ValueError) as exc:
            _reset_https_conn()
            if attempt + 1 >= max_retries:
                raise RuntimeError(f"OpenAI transport failure for {path}: {exc}") from exc
            time.sleep(min(20.0, 0.5 * (2**attempt)) + random.uniform(0.05, 0.35))
    raise RuntimeError(f"Exhausted retries for {path}")


def fetch_openai_files_catalog(api_key: str) -> dict[str, dict[str, Any]]:
    """Paginate `/v1/files` across all purposes (`assistants`, `user_data`, etc.) into `{file_id: metadata}`."""
    catalog: dict[str, dict[str, Any]] = {}
    after: str | None = None
    while True:
        q = "/files?limit=10000" + (f"&after={urllib.parse.quote(after)}" if after else "")
        page = openai_get_json(q, api_key)
        data = page.get("data") or []
        for item in data:
            if not isinstance(item, dict) or not item.get("id"):
                continue
            fid = str(item["id"])
            raw_fname = str(item.get("filename") or "").strip()
            catalog[fid] = {
                "filename": raw_fname,
                "bytes": int(item["bytes"]) if item.get("bytes") is not None else None,
            }
        if not page.get("has_more") or not data:
            break
        after = str(data[-1]["id"])
    return catalog


def fetch_openai_file_metadata(api_key: str, file_id: str) -> dict[str, Any]:
    """Retrieve single-file metadata from `/v1/files/{file_id}` on catalog miss."""
    item = openai_get_json(f"/files/{urllib.parse.quote(file_id)}", api_key)
    filename = str(item.get("filename") or "").strip()
    if not filename:
        raise RuntimeError(f"OpenAI /files/{file_id} metadata response missing filename")
    return {
        "filename": filename,
        "bytes": int(item["bytes"]) if item.get("bytes") is not None else None,
    }


def list_vector_store_files(api_key: str, vector_store_id: str) -> tuple[str, list[str]]:
    """Return `(vector_store_name, [file_id, ...])` for one OpenAI vector store."""
    vs_meta = openai_get_json(f"/vector_stores/{urllib.parse.quote(vector_store_id)}", api_key)
    vs_name = str(vs_meta.get("name") or vector_store_id).strip() or vector_store_id
    file_ids: list[str] = []
    after: str | None = None
    while True:
        q = f"/vector_stores/{urllib.parse.quote(vector_store_id)}/files?limit=100" + (
            f"&after={urllib.parse.quote(after)}" if after else ""
        )
        page = openai_get_json(q, api_key)
        data = page.get("data") or []
        for item in data:
            if isinstance(item, dict) and item.get("id"):
                file_ids.append(str(item["id"]))
        if not page.get("has_more") or not data:
            break
        after = str(data[-1]["id"])
    return vs_name, file_ids


def fetch_vector_store_file_content(api_key: str, vector_store_id: str, file_id: str) -> tuple[str, int]:
    """Fetch all parsed text pages for a file in an OpenAI vector store."""
    chunks: list[str] = []
    pages_fetched = 0
    next_page: str | None = None
    seen_tokens: set[str] = set()
    vs_q = urllib.parse.quote(vector_store_id)
    fid_q = urllib.parse.quote(file_id)

    while True:
        q = f"/vector_stores/{vs_q}/files/{fid_q}/content" + (
            f"?page={urllib.parse.quote(next_page)}" if next_page else ""
        )
        page = openai_get_json(q, api_key)
        pages_fetched += 1
        for item in page.get("data") or ():
            if isinstance(item, dict):
                txt = item.get("text")
                if txt:
                    chunks.append(str(txt))
        has_more = bool(page.get("has_more"))
        tok = page.get("next_page")
        if not has_more or not tok:
            break
        tok_s = str(tok)
        if tok_s in seen_tokens:
            break
        seen_tokens.add(tok_s)
        next_page = tok_s
    return "\n\n".join(chunks), pages_fetched


def _load_upload_ledger_hashes(ledger_path: Path | None) -> dict[str, str]:
    if ledger_path is None or not ledger_path.is_file():
        return {}
    out: dict[str, str] = {}
    for line in ledger_path.read_text(encoding="utf-8", errors="ignore").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        fid = rec.get("file_id")
        sha = rec.get("sha256")
        if fid and sha:
            out[str(fid)] = str(sha)
    return out


def _flush_openai_import_batch(
    conn: Any,
    doc_rows: list[tuple[Any, ...]],
    chunk_rows: list[tuple[Any, ...]],
    import_rows: list[tuple[Any, ...]],
) -> None:
    if not doc_rows and not chunk_rows and not import_rows:
        return
    if doc_rows or chunk_rows:
        _flush_ingest_batch(conn, doc_rows, chunk_rows)
    if import_rows:
        with conn.transaction():
            conn.execute("SET LOCAL statement_timeout = '0'")
            with conn.cursor() as cur:
                cur.executemany(
                    """
                    INSERT INTO omega_library_old.openai_file_imports (
                        vector_store_id, openai_file_id, vector_store_name, filename, openai_bytes,
                        doc_sha256, import_status, error_detail, page_count
                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
                    ON CONFLICT (vector_store_id, openai_file_id) DO UPDATE SET
                        vector_store_name = EXCLUDED.vector_store_name,
                        filename = EXCLUDED.filename,
                        openai_bytes = EXCLUDED.openai_bytes,
                        doc_sha256 = EXCLUDED.doc_sha256,
                        import_status = EXCLUDED.import_status,
                        error_detail = EXCLUDED.error_detail,
                        page_count = EXCLUDED.page_count,
                        imported_at = NOW()
                    """,
                    import_rows,
                )


def _resolve_file_metadata(
    api_key: str,
    catalog: dict[str, dict[str, Any]],
    file_id: str,
) -> tuple[dict[str, Any] | None, str | None]:
    meta = catalog.get(file_id)
    if meta and str(meta.get("filename") or "").strip():
        return meta, None
    try:
        fetched = fetch_openai_file_metadata(api_key, file_id)
    except (http.client.HTTPException, OSError, TimeoutError, ValueError, RuntimeError) as exc:
        return None, f"Metadata retrieval failed: {type(exc).__name__}: {exc}"[:300]
    catalog[file_id] = fetched
    return fetched, None


def _download_worker(
    args: tuple[str, str, str, str | None, int | None],
) -> tuple[str, str | None, int | None, str | None, str | None, int]:
    api_key, vs_id, file_id, filename, oai_bytes = args
    resolved_name = filename
    resolved_bytes = oai_bytes
    try:
        if not resolved_name:
            fetched = fetch_openai_file_metadata(api_key, file_id)
            resolved_name = str(fetched["filename"])
            resolved_bytes = fetched["bytes"]
        text, page_count = fetch_vector_store_file_content(api_key, vs_id, file_id)
        return (file_id, resolved_name, resolved_bytes, text, None, page_count)
    except (http.client.HTTPException, OSError, TimeoutError, ValueError, RuntimeError) as exc:
        prefix = "Metadata retrieval failed: " if not resolved_name else ""
        return (file_id, resolved_name, resolved_bytes, None, f"{prefix}{type(exc).__name__}: {exc}"[:300], 0)


def import_openai_vector_stores(
    uri: str,
    store_ids: list[str] | tuple[str, ...] = DEFAULT_OPENAI_STORE_IDS,
    *,
    api_key: str,
    workers: int = 12,
    commit_every: int = 100,
    chunk_words: int = 320,
    overlap_words: int = 24,
    max_files: int | None = None,
    ledger_path: Path | None = None,
    apply_schema_first: bool = True,
) -> dict[str, Any]:
    """Export files from OpenAI Vector Stores into PostgreSQL `omega_library_old`, deduplicated and resumable."""
    key = api_key.strip()
    if not key:
        raise ValueError("OPENAI_API_KEY is required for OpenAI vector store import")
    if workers <= 0:
        raise ValueError("workers must be positive")

    if apply_schema_first:
        apply_library_schema(uri)

    t0 = time.perf_counter()
    catalog = fetch_openai_files_catalog(key)
    ledger_shas = _load_upload_ledger_hashes(ledger_path)

    with _connect(uri, autocommit=True) as conn:
        completed_pairs = {
            (str(r[0]), str(r[1]))
            for r in conn.execute(
                "SELECT vector_store_id, openai_file_id FROM omega_library_old.openai_file_imports WHERE import_status <> 'failed'"
            ).fetchall()
        }
        known_file_sha = {
            str(r[0]): str(r[1])
            for r in conn.execute(
                """
                SELECT openai_file_id, doc_sha256
                  FROM omega_library_old.openai_file_imports
                 WHERE doc_sha256 IS NOT NULL AND import_status IN ('imported', 'dedup_existing_sha')
                """
            ).fetchall()
        }
        existing_indexed_shas = {
            str(r[0])
            for r in conn.execute("SELECT doc_sha256 FROM omega_library_old.documents WHERE status = 'indexed'").fetchall()
        }

        per_store: list[dict[str, Any]] = []
        totals = {
            "total_listed": 0,
            "skipped_already_processed": 0,
            "imported_new_docs": 0,
            "dedup_existing_sha": 0,
            "quarantined": 0,
            "failed": 0,
            "chunks_inserted": 0,
        }
        remaining_budget = max_files

        for vs_id in store_ids:
            vs_name, file_ids = list_vector_store_files(key, vs_id)
            store_stats = {
                "vector_store_id": vs_id,
                "vector_store_name": vs_name,
                "listed": len(file_ids),
                "skipped_already_processed": 0,
                "imported_new_docs": 0,
                "dedup_existing_sha": 0,
                "quarantined": 0,
                "failed": 0,
                "chunks_inserted": 0,
            }
            totals["total_listed"] += len(file_ids)

            pending_fetch: list[tuple[str, str, str, str | None, int | None]] = []
            pending_imports: list[tuple[Any, ...]] = []
            pending_docs: list[tuple[Any, ...]] = []
            pending_chunks: list[tuple[Any, ...]] = []

            for fid in file_ids:
                if (vs_id, fid) in completed_pairs:
                    store_stats["skipped_already_processed"] += 1
                    totals["skipped_already_processed"] += 1
                    continue

                if remaining_budget is not None and remaining_budget <= 0:
                    break

                cached_meta = catalog.get(fid)
                filename: str | None = (
                    str(cached_meta["filename"]).strip() if cached_meta and cached_meta.get("filename") else None
                )
                oai_bytes: int | None = cached_meta.get("bytes") if cached_meta else None

                known_sha = known_file_sha.get(fid) or ledger_shas.get(fid)
                if known_sha and known_sha in existing_indexed_shas:
                    resolved_meta, meta_err = _resolve_file_metadata(key, catalog, fid)
                    if meta_err is not None or resolved_meta is None:
                        store_stats["failed"] += 1
                        totals["failed"] += 1
                        pending_imports.append(
                            (vs_id, fid, vs_name, fid, oai_bytes, None, "failed", meta_err or "Missing metadata", 0)
                        )
                        if remaining_budget is not None:
                            remaining_budget -= 1
                        continue
                    filename = str(resolved_meta["filename"])
                    oai_bytes = resolved_meta["bytes"]
                    completed_pairs.add((vs_id, fid))
                    known_file_sha.setdefault(fid, known_sha)
                    pending_imports.append(
                        (vs_id, fid, vs_name, filename, oai_bytes, known_sha, "dedup_existing_sha", "Matched existing indexed SHA", 0)
                    )
                    store_stats["dedup_existing_sha"] += 1
                    totals["dedup_existing_sha"] += 1
                    if remaining_budget is not None:
                        remaining_budget -= 1
                    if len(pending_imports) >= commit_every:
                        _flush_openai_import_batch(conn, pending_docs, pending_chunks, pending_imports)
                        pending_docs.clear()
                        pending_chunks.clear()
                        pending_imports.clear()
                    continue

                pending_fetch.append((key, vs_id, fid, filename, oai_bytes))
                if remaining_budget is not None:
                    remaining_budget -= 1

            _flush_openai_import_batch(conn, pending_docs, pending_chunks, pending_imports)
            pending_docs.clear()
            pending_chunks.clear()
            pending_imports.clear()

            with ThreadPoolExecutor(max_workers=workers) as pool:
                for start in range(0, len(pending_fetch), commit_every):
                    batch = pending_fetch[start : start + commit_every]
                    results = list(pool.map(_download_worker, batch))
                    for fid, resolved_name, resolved_bytes, raw_text, err_detail, page_count in results:
                        if resolved_name:
                            catalog[fid] = {"filename": resolved_name, "bytes": resolved_bytes}
                        if err_detail is not None or raw_text is None or not resolved_name:
                            store_stats["failed"] += 1
                            totals["failed"] += 1
                            pending_imports.append(
                                (vs_id, fid, vs_name, resolved_name or fid, resolved_bytes, None, "failed", err_detail or "Missing file metadata", 0)
                            )
                            continue
                        filename = resolved_name
                        oai_bytes = resolved_bytes

                        cleaned = _B64_IMAGE_RE.sub("embedded-image-omitted", raw_text).replace("\x00", "")
                        raw_bytes = cleaned.encode("utf-8")
                        doc_sha = hashlib.sha256(raw_bytes).hexdigest()

                        if doc_sha in existing_indexed_shas:
                            completed_pairs.add((vs_id, fid))
                            known_file_sha[fid] = doc_sha
                            store_stats["dedup_existing_sha"] += 1
                            totals["dedup_existing_sha"] += 1
                            pending_imports.append(
                                (vs_id, fid, vs_name, filename, oai_bytes, doc_sha, "dedup_existing_sha", "Content SHA already indexed", page_count)
                            )
                            continue

                        orig_ext = Path(filename).suffix.lower() or ".txt"
                        classify_ext = ".pdf" if False else (orig_ext if orig_ext in {".md", ".txt"} else ".txt")
                        status, reason = classify_source_bytes(classify_ext, raw_bytes)
                        if status != "indexed":
                            completed_pairs.add((vs_id, fid))
                            store_stats["quarantined"] += 1
                            totals["quarantined"] += 1
                            pending_docs.append(
                                (doc_sha, "openai_export", vs_name, f"openai://{vs_id}", filename, orig_ext, Path(filename).stem[:240], len(raw_bytes), 0, 0, status, reason)
                            )
                            pending_imports.append(
                                (vs_id, fid, vs_name, filename, oai_bytes, doc_sha, status, reason, page_count)
                            )
                            continue

                        windows = chunk_text_words(cleaned, chunk_words=chunk_words, overlap_words=overlap_words)
                        if not windows:
                            completed_pairs.add((vs_id, fid))
                            store_stats["quarantined"] += 1
                            totals["quarantined"] += 1
                            pending_docs.append(
                                (doc_sha, "openai_export", vs_name, f"openai://{vs_id}", filename, orig_ext, Path(filename).stem[:240], len(raw_bytes), 0, 0, "quarantined_empty", "Extracted text contained 0 words")
                            )
                            pending_imports.append(
                                (vs_id, fid, vs_name, filename, oai_bytes, doc_sha, "quarantined_empty", "0 words after normalization", page_count)
                            )
                            continue

                        existing_indexed_shas.add(doc_sha)
                        completed_pairs.add((vs_id, fid))
                        known_file_sha[fid] = doc_sha
                        title = _infer_title(Path(filename), classify_ext, cleaned)
                        word_cnt = len(cleaned.split())
                        pending_docs.append(
                            (doc_sha, "openai_export", vs_name, f"openai://{vs_id}", filename, orig_ext, title, len(raw_bytes), word_cnt, len(windows), "indexed", None)
                        )
                        total_c = len(windows)
                        for idx, chunk_str in enumerate(windows):
                            pending_chunks.append(
                                (
                                    f"{doc_sha[:16]}:c{idx:05d}",
                                    doc_sha,
                                    "openai_export",
                                    vs_name,
                                    idx,
                                    total_c,
                                    len(chunk_str.split()),
                                    _sha256_text(chunk_str),
                                    chunk_str,
                                )
                            )
                        store_stats["imported_new_docs"] += 1
                        store_stats["chunks_inserted"] += total_c
                        totals["imported_new_docs"] += 1
                        totals["chunks_inserted"] += total_c
                        pending_imports.append(
                            (vs_id, fid, vs_name, filename, oai_bytes, doc_sha, "imported", None, page_count)
                        )

                    _flush_openai_import_batch(conn, pending_docs, pending_chunks, pending_imports)
                    pending_docs.clear()
                    pending_chunks.clear()
                    pending_imports.clear()
                    done = min(start + len(batch), len(pending_fetch))
                    if done % 500 == 0 or done == len(pending_fetch):
                        print(
                            f"[openai-import {vs_name}] {done}/{len(pending_fetch)} "
                            f"new={store_stats['imported_new_docs']} dedup={store_stats['dedup_existing_sha']} "
                            f"quarantined={store_stats['quarantined']} failed={store_stats['failed']}",
                            file=sys.stderr,
                            flush=True,
                        )

            per_store.append(store_stats)

    return {
        "status": "OK" if totals["failed"] == 0 else "PARTIAL_WITH_FAILURES",
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "totals": totals,
        "stores": per_store,
    }
