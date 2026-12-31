"""Offline incremental AlephIR driver. One database per trusted project and scope."""

import argparse
import json
import os
import shutil
import signal
import sqlite3
import subprocess
import sys
import tempfile
import time
import uuid
from collections import Counter
from pathlib import Path

from ..infrastructure import engine_client
from ..domain import module_identity as _module_identity
from ..infrastructure.corpus_oleans import EXPORT_IR_LEAN, _sha256_file
from ..infrastructure.corpus_shards import (
    _artifact_hash,
    _digest,
    ingest_shard,
    record_build,
)
from ..infrastructure.declaration_audit import discover
from ..infrastructure.reconstruction import VERIFIER_SHA256, reconstruct_shard

SCHEMA = """
CREATE TABLE IF NOT EXISTS worker_state(key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS worker_file(
 module TEXT PRIMARY KEY, path TEXT, source TEXT, fingerprint TEXT, imports TEXT);
CREATE TABLE IF NOT EXISTS worker_job(
 fingerprint TEXT, stage TEXT, status TEXT, attempts INTEGER DEFAULT 0,
 token TEXT, expires REAL, checkpoint REAL, result TEXT, error TEXT,
 PRIMARY KEY(fingerprint,stage));
CREATE VIEW IF NOT EXISTS current_job AS SELECT f.*, j.stage,j.status,j.attempts,
 j.token,j.expires,j.checkpoint,j.result,j.error FROM worker_file f
 JOIN worker_job j USING(fingerprint);
CREATE TABLE IF NOT EXISTS worker_member(
 fingerprint TEXT, decl_id INTEGER REFERENCES declaration(id), PRIMARY KEY(fingerprint,decl_id));
CREATE VIEW IF NOT EXISTS current_declaration AS
 SELECT d.*, j.fingerprint FROM current_job j JOIN worker_member w USING(fingerprint)
 JOIN declaration d ON d.id=w.decl_id
 WHERE j.stage='INDEX' AND j.status='done' AND d.stale=0 AND d.superseded_by IS NULL;
"""


def connect(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(path, timeout=60)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA journal_mode=WAL")
    db.executescript(SCHEMA)
    return db


def state(db, key, default=None):
    row = db.execute("SELECT value FROM worker_state WHERE key=?", (key,)).fetchone()
    return json.loads(row[0]) if row else default


def save(db, key, value):
    db.execute("INSERT OR REPLACE INTO worker_state VALUES (?,?)", (key, json.dumps(value)))


def environment(args):
    lean = shutil.which(args.lean)
    if not lean:
        raise RuntimeError("Lean executable missing")
    pin = args.root / "lean-toolchain"
    version = subprocess.check_output([lean, "--version"], cwd=args.root, timeout=30, text=True).strip()
    toolchain = pin.read_text().strip() if pin.exists() else version.split()[2].rstrip(",")
    if not version.startswith("Lean (version " + toolchain.split(":v")[-1] + ","):
        raise ValueError(f"{version} disagrees with {toolchain}")
    prefix = subprocess.check_output(
        [lean, "--print-prefix"], cwd=args.root, timeout=30, text=True
    ).strip()
    compiler = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    files = [
        compiler,
        engine_client.locate_engine_binary(),
        EXPORT_IR_LEAN,
        *Path(__file__).resolve().parents[1].rglob("*.py"),
    ]
    files += [
        args.root / f
        for f in ("lakefile.lean", "lakefile.toml", "lake-manifest.json")
        if (args.root / f).is_file()
    ]
    return {
        "toolchain": toolchain,
        "lean_bin": str(compiler),
        "version": version,
        "source_root": str(args.root),
        "package": args.scope or args.root.name,
        "snapshot": _digest(
            [
                version,
                VERIFIER_SHA256,
                args.body_nodes,
                args.proofs,
                sorted((p.name, _sha256_file(p)) for p in files),
            ]
        ),
    }


def scan(db, args):
    config = environment(args)
    folder = (args.root / args.scope).resolve()
    if not folder.is_dir() or not folder.is_relative_to(args.root):
        raise ValueError("invalid corpus scope")
    nodes, sources = {}, {}
    for src in discover(folder):
        if src.category != "live":
            continue
        path = (folder / src.path).relative_to(args.root).as_posix()
        name = _module_identity.module_of(path)
        if name in sources:
            raise ValueError(f"ambiguous module {name}")
        sources[name] = (path, src)
    for name, (_, src) in sources.items():
        nodes[name] = _module_identity.FingerprintNode(
            src.sha256,
            tuple((m, "resolved", m) if m in sources else (m, "external", None) for m in src.imports),
        )
    graph = _module_identity.fingerprint_dependencies(nodes)
    rows = []
    for name, (path, src) in sources.items():
        fp = _digest([config, name, graph.values[name].fingerprint])
        rows.append((name, path, src.sha256, fp, json.dumps([m for m in src.imports if m in nodes])))
    with db:
        db.execute("BEGIN IMMEDIATE")
        if (
            state(db, "config", config) != config
            and db.execute(
                "SELECT 1 FROM current_job WHERE status='running' AND expires>?", (time.time(),)
            ).fetchone()
        ):
            raise RuntimeError("a worker with different settings is active")
        domain = [str(args.root), args.scope]
        if state(db, "domain", domain) != domain:
            raise ValueError("use a separate database for each root and scope")
        old = dict(db.execute("SELECT module,fingerprint FROM worker_file"))
        changed = sum(old.get(r[0]) != r[3] for r in rows) + len(old.keys() - nodes.keys())
        if changed or state(db, "config") != config:
            db.execute("DELETE FROM worker_file")
            db.executemany("INSERT INTO worker_file VALUES (?,?,?,?,?)", rows)
            db.execute("""UPDATE worker_job SET token=NULL,status='pending',attempts=0
                          WHERE status='running' AND fingerprint NOT IN (SELECT fingerprint FROM worker_file)""")
            save(db, "changed", changed)
            save(db, "domain", domain)
            save(db, "config", config)
            save(db, "snapshot", _digest(sorted((r[0], r[3]) for r in rows)))
            for name, _, _, fp, _ in rows:
                cycle = "cycle" in graph.values[name].reasons
                db.execute(
                    """INSERT OR IGNORE INTO worker_job(fingerprint,stage,status,error)
                              VALUES (?,'INDEX',?,?)""",
                    (fp, "failed" if cycle else "pending", "import cycle" if cycle else None),
                )
        invalid = []
        for row in db.execute("SELECT * FROM current_job WHERE stage='INDEX' AND status='done'"):
            result = json.loads(row["result"])
            if not intact(result):
                invalid.append(row["module"])
        for row in db.execute("SELECT * FROM current_job WHERE stage='REPLAY' AND status='done'"):
            result = json.loads(row["result"])
            path = Path(result["report"])
            if not path.exists() or _sha256_file(path) != result.get("report_sha256"):
                db.execute(
                    """UPDATE worker_job SET status='pending',attempts=0,result=NULL
                            WHERE fingerprint=? AND stage='REPLAY'""",
                    (row["fingerprint"],),
                )
        for module in invalid:
            invalidate(db, module)
    return len(rows), changed


def invalidate(db, module):
    db.execute(
        """WITH RECURSIVE affected(name) AS (SELECT ? UNION
        SELECT f.module FROM worker_file f, json_each(f.imports) i JOIN affected ON i.value=affected.name)
        UPDATE worker_job SET status='pending',attempts=0,token=NULL,result=NULL,error=NULL
        WHERE fingerprint IN (SELECT fingerprint FROM worker_file WHERE module IN affected)""",
        (module,),
    )


def intact(receipt):
    return all(
        Path(p).is_file() and _artifact_hash(Path(p)) == sha for p, sha in receipt["artifacts"].items()
    )


def claim(db, lease, retries, ingest_only=False):
    with db:
        db.execute("BEGIN IMMEDIATE")
        now = time.time()
        db.execute(
            """UPDATE worker_job SET status=CASE WHEN attempts>=? THEN 'failed' ELSE 'pending' END,
                   token=NULL,error='lease expired' WHERE status='running' AND expires<?""",
            (retries, now),
        )
        db.execute("""WITH RECURSIVE failed(module) AS (
                 SELECT module FROM current_job WHERE stage='INDEX' AND status IN ('failed','blocked')
                 UNION SELECT f.module FROM worker_file f,json_each(f.imports) i
                   JOIN failed d ON d.module=i.value)
              UPDATE worker_job SET status='blocked',error='failed prerequisite'
              WHERE status='pending' AND fingerprint IN (
                SELECT fingerprint FROM worker_file JOIN failed USING(module))""")
        row = db.execute(
            """SELECT * FROM current_job j WHERE status='pending'
          AND (stage='INDEX' OR ?=0)
          AND NOT EXISTS (SELECT 1 FROM json_each(j.imports) i JOIN current_job d
              ON d.module=i.value AND d.stage='INDEX' WHERE d.status!='done')
          AND (stage='INDEX' OR EXISTS (SELECT 1 FROM current_job a
              WHERE a.fingerprint=j.fingerprint AND a.stage='INDEX' AND a.status='done'))
          ORDER BY stage=? DESC,attempts,module LIMIT 1""",
            (ingest_only, state(db, "next", "INDEX")),
        ).fetchone()
        if row is None:
            return None
        token = uuid.uuid4().hex
        db.execute(
            """UPDATE worker_job SET token=?,status='running',expires=?,attempts=attempts+1
                   WHERE fingerprint=? AND stage=?""",
            (token, now + lease, row["fingerprint"], row["stage"]),
        )
        save(db, "next", "REPLAY" if row["stage"] == "INDEX" else "INDEX")
        return dict(row, token=token)


def prerequisites(db, job):
    return db.execute(
        """WITH RECURSIVE deps(module) AS (SELECT value FROM json_each(?) UNION
        SELECT i.value FROM worker_file f JOIN deps USING(module), json_each(f.imports) i)
        SELECT * FROM current_job JOIN deps USING(module) WHERE stage='INDEX'""",
        (job["imports"],),
    )


def check_inputs(db, job, config):
    for row in [job, *prerequisites(db, job)]:
        if _sha256_file(Path(config["source_root"]) / row["path"]) != row["source"]:
            raise ValueError("source changed during job: " + row["module"])


def index(db, args, job, config, work):
    root = Path(config["source_root"])
    out = work / "lib"
    out.mkdir()
    artifacts = {}
    for dep in prerequisites(db, job):
        previous = json.loads(dep["result"])
        src = Path(previous["artifact"])
        dst = out / Path(dep["path"]).with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        for suffix in ("", ".private", ".server", ".ir"):
            part = Path(str(src) + suffix)
            if part.exists():
                try:
                    os.link(part, str(dst) + suffix)
                except OSError:
                    shutil.copyfile(part, str(dst) + suffix)
        artifacts[str(dst)] = previous["artifacts"][str(src)]
    target = out / Path(job["path"]).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    spec = dict(
        config,
        modules=[job["module"]],
        artifact_root=str(out),
        lean_path=[str(out)],
        dependency_snapshot=job["fingerprint"],
    )
    if not intact({"artifacts": artifacts}):
        raise ValueError("dependency artifact changed")
    build = subprocess.run(
        [
            config["lean_bin"],
            "-j",
            str(args.threads),
            "-M",
            str(args.memory),
            "--root",
            str(root),
            "-o",
            str(target),
            str(root / job["path"]),
        ],
        env=dict(os.environ, LEAN_PATH=str(out)),
        cwd=work,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
        text=True,
        errors="replace",
    )
    if build.returncode or not target.exists():
        raise ValueError(build.stdout[-1800:] or f"Lean exit {build.returncode}")
    check_inputs(db, job, config)
    manifest = record_build(spec, "worker Lean build " + job["fingerprint"])
    artifacts[str(target)] = manifest["modules"][job["module"]]["artifact_sha256"]
    report = ingest_shard(
        args.db, spec, manifest, work, include_proofs=args.proofs, max_body_nodes=args.body_nodes
    )
    entry = report["modules"][0]
    if entry["status"] != "INGESTED":
        raise ValueError(str(entry)[-2000:])
    return {
        "spec": spec,
        "build": manifest,
        "policy": report["policy_sha256"],
        "artifact": str(target),
        "artifacts": artifacts,
        "export": entry["export"],
    }


def execute(db, args, job, work):
    config = state(db, "config")
    check_inputs(db, job, config)
    if config != environment(args):
        raise RuntimeError("configuration changed since inventory")
    if job["stage"] == "INDEX":
        result = index(db, args, job, config, work)
    else:
        receipt = json.loads(
            db.execute(
                """SELECT result FROM current_job WHERE fingerprint=?
                            AND stage='INDEX'""",
                (job["fingerprint"],),
            ).fetchone()[0]
        )
        if not intact(receipt):
            raise ValueError("artifact changed")
        from ..infrastructure.conditions import normalize

        conditions = normalize(db, job["fingerprint"], receipt, work)
        report = reconstruct_shard(
            args.db, receipt["spec"], receipt["build"], work, policy_sha256=receipt["policy"]
        )
        if not report["complete"] or not intact(receipt):
            raise ValueError(str(report["rejected_inputs"]))
        (work / "reconstruction.json").write_text(json.dumps(report), encoding="utf-8")
        result = {
            k: report.get(k) for k in ("N", "R", "U", "attempt_outcomes", "reused_construction_attempts")
        }
        result.update(
            conditions=conditions,
            report=str(work / "reconstruction.json"),
            report_sha256=_sha256_file(work / "reconstruction.json"),
        )
    check_inputs(db, job, config)
    return result


def finish(db, job, result, error, retries):
    with db:
        db.execute("BEGIN IMMEDIATE")
        if not db.execute(
            "SELECT 1 FROM current_job WHERE token=? AND status='running'", (job["token"],)
        ).fetchone():
            return False
        fp = job["fingerprint"]
        if not error and job["stage"] == "INDEX":
            spec, build = result["spec"], result["build"]
            closure = f"build/v1:{build['environment_sha256']}:{result['artifacts'][result['artifact']]}"
            db.execute("DELETE FROM worker_member WHERE fingerprint=?", (fp,))
            inserted = db.execute(
                """INSERT INTO worker_member SELECT ?,d.id FROM declaration d
                JOIN module_build m ON m.id=d.module_build_id
                JOIN corpus_declaration_export e ON e.decl_id=d.id
                WHERE d.module=? AND m.package=? AND m.source_sha256=? AND m.import_closure_digest=?
                AND e.policy_sha256=? AND d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL""",
                (fp, job["module"], spec["package"], job["source"], closure, result["policy"]),
            ).rowcount
            if inserted != result["export"]["accepted_records"]:
                raise ValueError("IR membership mismatch")
            db.execute(
                "INSERT OR IGNORE INTO worker_job(fingerprint,stage,status) VALUES (?,'REPLAY','pending')",
                (fp,),
            )
        status = "done" if not error else ("failed" if job["attempts"] + 1 >= retries else "pending")
        db.execute(
            """UPDATE worker_job SET status=?,result=?,error=?,checkpoint=?,token=NULL,expires=NULL
                      WHERE token=?""",
            (status, json.dumps(result), error, time.time(), job["token"]),
        )
        return True


def supervise(db, args, job):
    import psutil

    tree = []
    start = time.monotonic()
    work = Path(tempfile.mkdtemp(dir=args.db.parent, prefix=".aleph-"))
    peak = 0
    result = error = None
    with (work / "process.log").open("wb") as log:
        proc = subprocess.Popen(
            [sys.executable, "-m", "aleph_ir.infrastructure.worker", *sys.argv[1:], "--child", job["token"], str(work)],
            stdout=log,
            stderr=log,
        )
        try:
            while proc.poll() is None:
                parent = psutil.Process(proc.pid)
                tree = [parent, *parent.children(recursive=True)]
                rss = 0
                for process in tree:
                    try:
                        rss += process.memory_info().rss
                    except psutil.NoSuchProcess:
                        pass
                peak = max(peak, rss)
                if rss > args.memory * 2**20 or time.monotonic() - start > args.timeout:
                    raise RuntimeError("memory or time budget exceeded")
                if shutil.disk_usage(work).free < args.reserve * 2**20:
                    raise RuntimeError("disk reserve reached")
                with db:
                    if not db.execute(
                        "UPDATE worker_job SET expires=? WHERE token=? AND status='running'",
                        (time.time() + args.lease, job["token"]),
                    ).rowcount:
                        raise RuntimeError("lease lost")
                    save(db, "resources", {"rss": rss, "peak": peak, "pid": proc.pid})
                time.sleep(min(1, args.lease / 4))
        except psutil.NoSuchProcess:
            proc.wait()
        except (RuntimeError, OSError, sqlite3.Error, psutil.Error) as exc:
            for p in reversed(tree):
                try:
                    p.kill()
                except psutil.NoSuchProcess:
                    pass
            proc.wait()
            error = str(exc) or type(exc).__name__
    try:
        if proc.returncode or error:
            raise RuntimeError(
                error
                or (work / "process.log").read_text(errors="replace")[-2200:]
                or f"exit {proc.returncode}"
            )
        result = json.loads((work / "result.json").read_text(encoding="utf-8"))
        check_inputs(db, job, state(db, "config"))
        result.update(seconds=time.monotonic() - start, peak_rss=peak)
        finish(db, job, result, None, args.retries)
    except (ValueError, OSError, RuntimeError, sqlite3.Error, KeyError, TypeError) as exc:
        error = str(exc)
        finish(db, job, None, error, args.retries)
    print(
        json.dumps(
            {
                "module": job["module"],
                "stage": job["stage"],
                "error": error,
                "seconds": time.monotonic() - start,
            }
        ),
        flush=True,
    )


def status(db):
    counts = Counter()
    last = 0
    summary = {
        "files": db.execute("SELECT count(*) FROM worker_file").fetchone()[0],
        "snapshot": state(db, "snapshot"),
        "last_change_count": state(db, "changed"),
        "resources": state(db, "resources"),
        "stopped": state(db, "stop", False),
        "inventory_error": state(db, "inventory_error"),
    }
    for row in db.execute("SELECT stage,status,result,checkpoint FROM current_job"):
        counts[row["stage"] + "." + row["status"]] += 1
        if row["status"] == "done":
            last = max(last, row["checkpoint"])
            if row["stage"] == "REPLAY":
                r = json.loads(row["result"])
                counts.update(
                    reconstructed=r["R"],
                    residuals=r["U"],
                    theorems=r["N"],
                    failed_attempts=sum(n for k, n in r["attempt_outcomes"].items() if k != "CHECKED"),
                )
    if not any(counts[s + ".running"] for s in ("INDEX", "REPLAY")):
        summary["resources"] = None
    if counts["INDEX.done"]:
        counts["declarations"], counts["proofs"] = db.execute("""SELECT count(*),
           count(CASE WHEN kind='theorem' AND body_root IS NOT NULL THEN 1 END)
           FROM current_declaration""").fetchone()
    if counts["REPLAY.done"]:
        from ..infrastructure.conditions import metrics

        counts.update(metrics(db, VERIFIER_SHA256))
    return dict(
        summary,
        counts=dict(counts),
        checkpoint=last or None,
        idle_seconds=time.time() - last if last else None,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "command",
        choices=[
            "doctor",
            "inventory",
            "ingest",
            "run",
            "status",
            "report",
            "failures",
            "retry",
            "stop",
            "verify",
            "query",
        ],
    )
    parser.add_argument(
        "--relation",
        choices=(
            "domain",
            "conclusion",
            "instance",
            "mechanism",
            "permutation",
            "extra-true",
            "type",
            "proof",
            "value",
            "affected",
            "skeleton",
            "generalization",
        ),
    )
    parser.add_argument("--name")
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--scope", default="")
    parser.add_argument("--db", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--continuous", action="store_true")
    mode.add_argument("--once", action="store_true")
    parser.add_argument("--child", nargs=2, help=argparse.SUPPRESS)
    parser.add_argument("--proofs", action="store_true")
    for key, default in {
        "timeout": 300,
        "lease": 60,
        "retries": 2,
        "reserve": 512,
        "memory": 3072,
        "threads": 2,
        "interval": 60,
        "body_nodes": 10000,
    }.items():
        parser.add_argument("--" + key.replace("_", "-"), type=int, default=default)
    args = parser.parse_args()
    if any(type(x) is int and x < 1 for x in vars(args).values()):
        parser.error("limits must be positive")
    args.root, args.db = args.root.resolve(), args.db.resolve()
    db = connect(args.db)
    if args.child:
        token, directory = args.child
        job = db.execute("SELECT * FROM current_job WHERE token=?", (token,)).fetchone()
        result = execute(db, args, job, Path(directory))
        (Path(directory) / "result.json").write_text(json.dumps(result), encoding="utf-8")
        return
    cmd = args.command
    if cmd == "doctor":
        import psutil

        print(json.dumps(dict(environment(args), psutil=psutil.__version__), indent=2))
    elif cmd in ("status", "report"):
        print(json.dumps(status(db), indent=2))
        if cmd == "report":
            for r in db.execute(
                "SELECT module,stage,status,result,error FROM current_job ORDER BY module,stage"
            ):
                print(json.dumps(dict(r)))
    elif cmd == "query":
        from ..infrastructure.conditions import query

        if not args.name or not args.relation:
            parser.error("query requires --name and --relation")
        for row in query(db, args.relation, args.name):
            print(json.dumps(dict(row)))
    elif cmd == "failures":
        for row in db.execute(
            "SELECT module,stage,attempts,error FROM current_job WHERE error IS NOT NULL"
        ):
            print(json.dumps(dict(row)))
    elif cmd == "stop":
        with db:
            save(db, "stop", True)
    elif cmd == "retry":
        with db:
            db.execute("""UPDATE worker_job SET attempts=0,status='pending',error=NULL
                          WHERE status IN ('blocked','failed')""")
    elif cmd == "verify":
        result = engine_client.backfill(args.db)
        print(json.dumps(result.payload))
        if result.outcome != "accepted":
            raise SystemExit(1)
    elif cmd == "inventory":
        print(scan(db, args))
    else:
        import psutil

        psutil.Process().memory_info()
        with db:
            save(db, "stop", False)

        stopping = False

        def stop(*_):
            nonlocal stopping
            stopping = True

        signal.signal(signal.SIGTERM, stop)
        signal.signal(signal.SIGINT, stop)
        deadline = 0
        while not stopping and not state(db, "stop"):
            if deadline <= time.monotonic():
                try:
                    scan(db, args)
                except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
                    with db:
                        save(db, "inventory_error", str(exc))
                    if not args.continuous:
                        raise
                    print(json.dumps({"stage": "INVENTORY", "error": str(exc)}), flush=True)
                    for _ in range(args.interval):
                        if stopping or state(db, "stop"):
                            break
                        time.sleep(1)
                    continue
                with db:
                    save(db, "inventory_error", None)
                deadline = time.monotonic() + args.interval if args.continuous else float("inf")
            if shutil.disk_usage(args.db.parent).free < args.reserve * 2**20:
                if not args.continuous:
                    raise RuntimeError("disk reserve reached")
            elif job := claim(db, args.lease, args.retries, cmd == "ingest"):
                supervise(db, args, job)
                continue
            if not args.continuous:
                break
            time.sleep(1)
        summary = status(db)
        print(json.dumps(summary))
        if not args.continuous and any(
            n and k.endswith((".failed", ".blocked")) and (cmd != "ingest" or k.startswith("INDEX."))
            for k, n in summary["counts"].items()
        ):
            raise SystemExit(1)


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main, keep_rc=False))
