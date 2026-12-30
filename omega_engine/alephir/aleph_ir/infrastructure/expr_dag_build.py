"""Bootstrap trusted, import-free sources into an isolated .olean root."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile

from ..domain.module_identity import module_of
from ..infrastructure.inventory_store import root_id_of
from ..infrastructure.expr_dag import Archive, ingest, sha


def candidates(db, source, output, compiler, limit, retry_failed=False):
    if limit < 1:
        raise ValueError("positive limit required")
    query = """SELECT path,sha256,record_json FROM inventory_state
               WHERE stale=0 AND classification='ok'
               AND json_array_length(record_json,'$.imports')=0
               ORDER BY path"""
    rid = root_id_of(str(source))
    for rel, digest, data in db.execute(query):
        rec = json.loads(data)
        if rec.get("non_lean_imports") or rec.get("import_parse_anomalies"):
            continue
        if rec.get("root_id") != rid or rec["module"] != module_of(rel):
            raise ValueError("use an inventory scanned at the module root")
        if rec["pinned_toolchain"] != "leanprover/lean4:v" + compiler:
            raise ValueError("inventory toolchain differs from --compiler")
        src = (source / rel).resolve()
        obj = (output / rel).with_suffix(".olean").resolve()
        if not src.is_relative_to(source) or not obj.is_relative_to(output):
            raise ValueError("invalid inventory path")
        if obj.exists():
            receipt = json.loads(obj.with_suffix(".build.json").read_text(encoding="utf8"))
            if (receipt["source"] != digest or receipt["compiler"] != compiler
                    or receipt["artifact"] != sha(obj) or sha(src) != digest):
                raise ValueError(f"changed input or output at {rel}: start a new snapshot")
            continue
        failure = obj.with_suffix(".failed.json")
        if failure.exists() and not retry_failed:
            last = json.loads(failure.read_text(encoding="utf8"))
            if last["source"] == digest and last["compiler"] == compiler:
                continue
        yield src, obj, digest
        limit -= 1
        if limit == 0:
            return


def build(job, source, lean, compiler, timeout):
    src, obj, digest = job
    obj.parent.mkdir(parents=True, exist_ok=True)
    if sha(src) != digest:
        return dict(file=str(src), status="source-changed")
    with tempfile.TemporaryDirectory(dir=obj.parent) as td:
        tmp = Path(td, obj.name)
        try:
            proc = subprocess.run([lean, "-R", str(source), "-DautoImplicit=false",
                                   "-o", str(tmp), str(src)], stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=timeout)
        except subprocess.TimeoutExpired:
            return dict(file=str(src), status="timeout")
        if proc.returncode or not tmp.is_file():
            return dict(file=str(src), status="failed",
                        diagnostic=proc.stdout.decode("utf8", "replace")[:800])
        if sha(src) != digest:
            return dict(file=str(src), status="source-changed")
        receipt = dict(source=digest, compiler=compiler, artifact=sha(tmp))
        obj.with_suffix(".build.json").write_text(json.dumps(receipt), encoding="utf8")
        tmp.replace(obj)
        return dict(file=str(src), status="built")


def main():
    p = argparse.ArgumentParser()
    for key in ("inventory", "source", "output", "db"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--lean", default="lean")
    p.add_argument("--compiler", required=True)
    p.add_argument("--limit", type=int, default=32)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--timeout", type=int, default=120)
    p.add_argument("--proofs", action="store_true")
    p.add_argument("--retry-failed", action="store_true")
    args = p.parse_args()
    source, output = args.source.resolve(), args.output.resolve()
    if output.is_relative_to(source) or not source.is_dir():
        p.error("use an existing module root and a separate output directory")
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if "version " + args.compiler + "," not in version:
        p.error("wrong Lean version")
    with closing(sqlite3.connect(args.inventory.resolve().as_uri() + "?mode=ro", uri=True)) as db:
        jobs = list(candidates(db, source, output, args.compiler, args.limit, args.retry_failed))
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda job: build(job, source, args.lean, args.compiler,
                                                  args.timeout), jobs))
    failures = [r for r in results if r["status"] != "built"]
    for (_, obj, digest), result in zip(jobs, results):
        if result["status"] in ("failed", "timeout"):
            obj.with_suffix(".failed.json").write_text(
                json.dumps(dict(result, source=digest, compiler=args.compiler)), encoding="utf8")
    stats = dict(built=len(results)-len(failures), failures=failures)
    if output.exists() and any(output.rglob("*.olean")):
        with closing(sqlite3.connect(args.db)) as db:
            archive = Archive(db)
            stats.update(ingest(archive, output, output, args.compiler, args.lean, args.proofs))
            stats.update(archive.summary())
    print(json.dumps(stats, sort_keys=True))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main, keep_rc=False))
