"""Driver for the substitution-compression experiment.

AuthorityEffect: None. Reads the frozen corpus (corpus.py) and the
frozen split, mines rules on training records only, benchmarks the
candidate against the three production encodings on train, held-out,
pilot-slice and full sets, verifies with the Python decoder and with
the independent Rust decoder, and writes the exact ledger.

Run inside a large-stack thread: the production DAG intern and the
anti-unification owner are recursive over real proof trees.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import threading
import time
import tracemalloc
from pathlib import Path

HERE = Path(__file__).resolve().parent

from aleph_ir.infrastructure import executables, process_metrics  # noqa: E402
from aleph_ir.infrastructure.production_archive import canon_record, dumps  # noqa: E402
from . import subst  # noqa: E402

CORPUS = HERE / "corpus"
RESULTS = HERE / "results"
RUST_BIN = Path(os.environ.get(
    "SUBST_RUST_BIN",
    str(HERE.parents[3] / "src" / "alephir" / "target" / "release"
        / executables.exe_filename("aleph-ir-subst-verify"))))
DECODER_SOURCE = HERE / "subst.py"


def load_jsonl(path):
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if line.strip():
            rows.append(json.loads(line))
    return rows


def rust_verify(archive, reference_rows, tag):
    archive_path = RESULTS / f"archive_{tag}.json"
    reference_path = RESULTS / f"reference_{tag}.jsonl"
    archive_path.write_text(dumps(archive), encoding="utf-8")
    with reference_path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in reference_rows:
            handle.write(dumps(canon_record(row)) + "\n")
    if not RUST_BIN.is_file():
        return {"ok": False, "reasons": ["rust-verifier-not-built"],
                "independent_implementation": True}
    proc = subprocess.run(
        [str(RUST_BIN), "--archive", str(archive_path),
         "--reference", str(reference_path)],
        capture_output=True, timeout=1800)
    try:
        report = json.loads(proc.stdout.decode("utf-8"))
    except json.JSONDecodeError:
        report = {"ok": False, "reasons": ["rust-verifier-output"],
                  "detail": proc.stderr.decode("utf-8", "replace")[:500]}
    report["exit"] = proc.returncode
    return report


def bench_set(name, records, rules, decoder_source_bytes):
    started = time.perf_counter()
    results, archive = subst.benchmark(records, rules, decoder_source_bytes)
    results["_encode_plus_bench_seconds"] = time.perf_counter() - started
    results["_records"] = len(records)
    # Python (same-implementation) verification, reported separately.
    decoded = subst.decode_records(archive)
    results["_python_verify"] = subst.compare_records(records, decoded)
    results["_rust_verify"] = rust_verify(archive, records, name)
    return results, archive


def main():
    RESULTS.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((CORPUS / "corpus_manifest.json").read_text())
    split = json.loads((CORPUS / "split_manifest.json").read_text())
    split_digest = hashlib.sha256(
        ((CORPUS / "split_manifest.json").read_bytes())).hexdigest()
    if split_digest != manifest["split_manifest_sha256"]:
        raise SystemExit("split manifest digest mismatch: refusing to mine")
    records = [canon_record(r) for r in load_jsonl(CORPUS / "reference.jsonl")]
    if len(records) != manifest["record_count"]:
        raise SystemExit("corpus record count mismatch")
    by_split = {"side": [], "train": [], "heldout": []}
    for record in records:
        info = split["modules"].get(record["module"])
        if info is None or info["status"] != "exported":
            raise SystemExit(f"record from unlisted module {record['module']}")
        by_split[info["split"]].append(record)
    decoder_source_bytes = len(DECODER_SOURCE.read_bytes())
    ledger = {
        "schema": "aleph_ir.subst-ledger/v1", "authority_effect": "None",
        "base_commit": manifest["base_commit"],
        "toolchain": manifest["toolchain"],
        "exporter_sha256": manifest["exporter_sha256"],
        "corpus_manifest_sha256": hashlib.sha256(
            (CORPUS / "corpus_manifest.json").read_bytes()).hexdigest(),
        "split_manifest_sha256": split_digest,
        "counts": {k: len(v) for k, v in by_split.items()},
        "counts_total": len(records),
        "decoder_source_bytes_incremental": decoder_source_bytes,
        "kernel_replay": "not-claimed",
        "sets": {},
    }
    # 1. Small proof-bearing slice first: the trunk (pilot) modules,
    # end to end, rules mined on the slice itself (labelled as such;
    # the headline number is the held-out run below).
    pilot_rules, pilot_report = subst.mine_rules(
        [t for r in by_split["side"]
         for t in (r["type_tree"], r["body_tree"]) if t is not None],
        progress=lambda s: print("pilot:", s, flush=True))
    ledger["pilot_mining"] = pilot_report
    pilot_results, _ = bench_set("pilot", by_split["side"], pilot_rules,
                                  decoder_source_bytes)
    ledger["sets"]["pilot"] = pilot_results
    # 2. Main run: mine on train only.
    train_trees = [t for r in by_split["train"]
                   for t in (r["type_tree"], r["body_tree"]) if t is not None]
    started = time.perf_counter()
    rules, mining_report = subst.mine_rules(
        train_trees, progress=lambda s: print("train:", s, flush=True))
    ledger["mining_seconds"] = time.perf_counter() - started
    ledger["mining"] = mining_report
    ledger["rules_mined"] = len(rules)
    for name in ("train", "heldout"):
        results, _archive = bench_set(name, by_split[name], rules,
                                      decoder_source_bytes)
        ledger["sets"][name] = results
    all_results, _ = bench_set("all", records, rules, decoder_source_bytes)
    ledger["sets"]["all"] = all_results
    # 3. Verdict on held-out real exports only.
    held = ledger["sets"]["heldout"]
    encodings = ("literal", "dag", "dag-strings")
    best_raw = min(encodings, key=lambda e: held[e]["raw_bytes"])
    best_zlib = min(encodings, key=lambda e: held[e]["zlib9_bytes"])
    cand = held["subst"]
    ledger["verdict"] = {
        "set": "heldout",
        "best_baseline_raw": best_raw,
        "best_baseline_zlib9": best_zlib,
        "candidate_raw_bytes": cand["raw_bytes"],
        "candidate_zlib9_bytes": cand["zlib9_bytes"],
        "baseline_raw_bytes": held[best_raw]["raw_bytes"],
        "baseline_zlib9_bytes": held[best_zlib]["zlib9_bytes"],
        "beats_raw": cand["raw_bytes"] < held[best_raw]["raw_bytes"],
        "beats_zlib9": cand["zlib9_bytes"] < held[best_zlib]["zlib9_bytes"],
        "incumbent_retained": not (
            cand["raw_bytes"] < held[best_raw]["raw_bytes"]
            and cand["zlib9_bytes"] < held[best_zlib]["zlib9_bytes"]),
    }
    ledger["peak_rss_kb"] = process_metrics.peak_rss_kb()
    (RESULTS / "ledger.json").write_text(dumps(ledger) + "\n",
                                          encoding="utf-8")
    print(dumps({"verdict": ledger["verdict"],
                 "counts": ledger["counts"]}))
    return 0


if __name__ == "__main__":
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 * 1024 * 1024)
    tracemalloc.start()
    thread = threading.Thread(target=lambda: sys.exit(main()))
    thread.start()
    thread.join()
