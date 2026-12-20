"""Run the Aleph IR corpus and reconstruction verticals against one SQLite store."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from .corpus_pipeline import ingest_shard, record_build
from .reconstruction import reconstruct_shard


def _read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def _write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, mode="w",
                                     encoding="utf-8") as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write("\n")
        temporary = Path(stream.name)
    temporary.replace(path)


def _nul_records(stream):
    carry = b""
    while chunk := stream.read(65536):
        *records, carry = (carry + chunk).split(b"\0")
        yield from records
    if carry:
        raise ValueError("unterminated Git tree record")


def inventory_tree(repo: Path, revision: str, out: Path, prefixes=()):
    """Record tracked Lean paths and exact Git blob identities without checking out blobs."""
    oid = subprocess.check_output(["git", "rev-parse", "--verify", revision + "^{commit}"],
                                  cwd=repo, text=True).strip()
    cmd = ["git", "ls-tree", "-rz", oid, "--", *prefixes]
    out.parent.mkdir(parents=True, exist_ok=True)
    counts = Counter()
    with subprocess.Popen(cmd, cwd=repo, stdout=subprocess.PIPE) as proc:
        with out.open("w", encoding="utf-8") as manifest:
            for line in _nul_records(proc.stdout):
                meta, raw_path = line.split(b"\t", 1)
                path = raw_path.decode("utf-8", errors="surrogateescape")
                _, kind, blob = meta.split()
                if kind != b"blob" or not path.endswith(".lean"):
                    continue
                parts = path.split("/")
                location = ("/".join(parts[:4] if parts[:3] == ["fm", "lean", "External"] else parts[:3])
                            if parts[:2] == ["fm", "lean"] else parts[0])
                counts[location] += 1
                manifest.write(json.dumps({
                    "revision": oid, "path": path, "blob": blob.decode("ascii"),
                    "location": location, "status": "SOURCE_INVENTORIED",
                }) + "\n")
        if proc.wait():
            raise RuntimeError("git ls-tree failed")
    return {"revision": oid, "sources": sum(counts.values()), "locations": dict(sorted(counts.items()))}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    inventory = sub.add_parser("inventory", help="inventory Lean source identities at a Git revision")
    inventory.add_argument("--repo", type=Path, default=Path("."))
    inventory.add_argument("--revision", default="HEAD")
    inventory.add_argument("--prefix", action="append", default=[])
    inventory.add_argument("--out", type=Path, required=True)
    seal = sub.add_parser("record-build", help="hash the sources and artifacts of an identified build")
    seal.add_argument("--spec", type=Path, required=True)
    seal.add_argument("--evidence", required=True)
    seal.add_argument("--out", type=Path, required=True)
    for command in ("ingest", "reconstruct", "run"):
        lane = sub.add_parser(command)
        lane.add_argument("--db", type=Path, required=True)
        lane.add_argument("--spec", type=Path, action="append", required=True)
        lane.add_argument("--build", type=Path, action="append", required=True)
        lane.add_argument("--out", type=Path, required=True)
        if command != "reconstruct":
            lane.add_argument("--include-proofs", action="store_true")
            lane.add_argument("--max-body-nodes", type=int, default=0)
            lane.add_argument("--chunk-size", type=int, default=8)
        if command == "reconstruct":
            lane.add_argument("--policy-sha256", help="select one recorded export policy")
        if command != "ingest":
            lane.add_argument("--limit-per-construction", type=int, default=24)
    args = parser.parse_args(argv)

    if args.command == "inventory":
        print(json.dumps(inventory_tree(args.repo, args.revision, args.out, args.prefix)))
        return 0
    if args.command == "record-build":
        _write(args.out, record_build(_read(args.spec), args.evidence))
        return 0
    if len(args.spec) != len(args.build):
        parser.error("supply one --build per --spec")
    if args.command != "run" and len(args.spec) != 1:
        parser.error("multiple shards require run")
    shards = [(_read(spec), _read(build)) for spec, build in zip(args.spec, args.build)]
    work_dir = args.out.parent / (args.out.stem + "-work")

    def ingest(shard, path):
        return ingest_shard(args.db, *shard, path, include_proofs=args.include_proofs,
                            max_body_nodes=args.max_body_nodes, chunk_size=args.chunk_size)

    def replay(shard, path, policy_sha256=None):
        return reconstruct_shard(args.db, *shard, path, policy_sha256=policy_sha256,
                                 limit_per_construction=args.limit_per_construction)

    partial = False
    if args.command == "reconstruct":
        result = replay(shards[0], work_dir, args.policy_sha256)
        report = {"reconstruction": result}
        partial = not result["complete"]
    else:
        reports = []
        with ThreadPoolExecutor(max_workers=1) as lane:
            future = lane.submit(ingest, shards[0], work_dir / "shard-0")
            for i, shard in enumerate(shards):
                receipt = future.result()
                if i + 1 < len(shards):
                    future = lane.submit(ingest, shards[i + 1], work_dir / f"shard-{i + 1}")
                report = {"ingestion": receipt}
                statuses = [row["status"] for row in receipt["modules"]]
                partial |= any(status != "INGESTED" for status in statuses)
                if args.command == "run" and "INGESTED" in statuses:
                    result = replay(shard, work_dir / f"shard-{i}", receipt["policy_sha256"])
                    report["reconstruction"] = result
                    partial |= not result["complete"]
                reports.append(report)
                if len(shards) > 1:
                    _write(args.out, {"shards": reports, "shards_requested": len(shards)})
        report = reports[0] if len(reports) == 1 else {"shards": reports}
    _write(args.out, report)
    return int(partial)


if __name__ == "__main__":
    raise SystemExit(main())
