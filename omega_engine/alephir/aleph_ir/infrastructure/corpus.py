"""Stream trusted ExportIR shards into a snapshot and mine reversible type patterns."""
import argparse
import hashlib
import json
import os
from pathlib import Path

from ..domain import ir

from ..infrastructure import index_builds as _index_builds
from ..infrastructure import index_schema as _index_schema
from ..domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA, parse_export_receipts


def wire(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()


CHILD_START = {"@": 1, "pi": 2, "lam": 2, "let": 2, "proj": 3}


def factor(tree):
    """Number constant names by first occurrence. Preserve aliasing and level arguments."""
    names = []
    slots = {}

    def visit(node):
        if not isinstance(node, list) or not node:
            raise ValueError("expected an expression")
        tag = node[0]
        if tag == "c":
            _, name, levels = node
            key = wire(name)
            if key not in slots:
                slots[key] = len(names)
                names.append(name)
            return ["slot", slots[key], levels]
        start = CHILD_START.get(tag)
        if start is None:
            if tag not in {"sort", "v", "nat", "str"}:
                raise ValueError(f"unsupported expression {tag}")
            return node
        return node[:start] + [visit(child) for child in node[start:]]

    return visit(tree), names


def restore(pattern, names):
    if pattern[0] == "slot":
        return ["c", names[pattern[1]], pattern[2]]
    start = CHILD_START.get(pattern[0])
    if start is None:
        return pattern
    return pattern[:start] + [restore(child, names) for child in pattern[start:]]


def shard_paths(directory):
    def fail(error):
        raise error

    for root, dirs, files in os.walk(directory, onerror=fail):
        dirs.sort()
        for name in sorted(files):
            if name.endswith(".jsonl"):
                yield Path(root, name)


def ingest(conn, directory, package, compiler):
    """One immutable module per package. A failed module rolls back with its marker."""
    conn.execute("""CREATE TABLE IF NOT EXISTS corpus_shard(
        package TEXT, module TEXT, compiler TEXT, digest TEXT, receipt TEXT,
        PRIMARY KEY(package,module))""")
    if not package or not compiler:
        raise ValueError("package and compiler required")
    stats = dict(shards=0, skipped=0, inserted=0)
    for path in shard_paths(directory):
        receipts = parse_export_receipts(path.with_suffix(".receipt").read_text(encoding="utf8"))
        if len(receipts) != 1:
            raise ValueError(f"{path}: expected one receipt")
        receipt = receipts[0]
        module = receipt.get("module_identity")
        if (not module or receipt.get("module_identity_complete") is not True
                or receipt.get("compiler_identity") != compiler
                or receipt.get("schema") != EXPORT_RECEIPT_SCHEMA
                or receipt.get("process_outcome") != "emitted"
                or receipt.get("truncation") is not False):
            raise ValueError(f"{path}: incomplete or incompatible export")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
            stream.seek(0)
            with conn:
                conn.execute("BEGIN IMMEDIATE")
                first = conn.execute("SELECT compiler FROM corpus_shard LIMIT 1").fetchone()
                if first is None and conn.execute("SELECT 1 FROM declaration LIMIT 1").fetchone():
                    raise ValueError("use a dedicated snapshot database")
                if first and first[0] != compiler:
                    raise ValueError("mixed compiler versions")
                old = conn.execute("SELECT digest,receipt FROM corpus_shard WHERE package=? AND module=?",
                                   (package, module)).fetchone()
                metadata = json.dumps(receipt, sort_keys=True)
                if old:
                    if old != (digest, metadata):
                        raise ValueError(f"{module}: changed shard requires a new snapshot")
                    stats["skipped"] += 1
                    continue
                conn.execute("INSERT INTO corpus_shard VALUES (?,?,?,?,?)",
                             (package, module, compiler, digest, metadata))
                records = checked_records(stream, receipt, digest)
                result = _index_builds.ingest_records(conn, records, owner=package)
                stats["inserted"] += result["inserted"]
                stats["shards"] += 1
    if not stats["shards"] and not stats["skipped"]:
        raise ValueError("no JSONL shards found")
    return stats


def checked_records(stream, receipt, digest):
    # EPIC000 A3 follow-up (a): enforce the receipt's proof_body_policy
    # against the records themselves.  The policy must be present, must
    # agree with the receipt's extracted-proof flags, and must match the
    # theorem bodies actually carried: with proofs "omitted" no theorem
    # record may carry a body; with proofs "included" every theorem
    # record must carry one (ExportIR's own behaviour on both settings).
    policy = receipt.get("proof_body_policy")
    if policy not in ("included", "omitted"):
        raise ValueError("export receipt has no usable proof_body_policy")
    if receipt.get("theorem_body_is_extracted_proof") is not (policy == "included"):
        raise ValueError("proof_body_policy disagrees with "
                         "theorem_body_is_extracted_proof")
    if receipt.get("omitted_theorem_body_is_extracted_proof") is not False:
        raise ValueError("omitted theorem body claimed as extracted proof")
    actual = hashlib.sha256()
    count = 0
    for line in stream:
        actual.update(line)
        record = ir.DeclRecord.from_json(json.loads(line))
        if (record.module != receipt["module_identity"] or not record.type_tree
                or record.source_file != receipt["requested_artifact"]):
            raise ValueError("record and receipt disagree")
        if record.kind == "theorem":
            if policy == "omitted" and record.body_tree is not None:
                raise ValueError("theorem body present under "
                                 "proof_body_policy=omitted")
            if policy == "included" and record.body_tree is None:
                raise ValueError("theorem body missing under "
                                 "proof_body_policy=included")
        count += 1
        yield record
    if count != receipt["records_emitted"] or actual.hexdigest() != digest:
        raise ValueError("export count or digest changed")


def mine(conn, limit=20):
    """Compare dictionary coding against distinct exact types, charging all residuals."""
    if limit < 1:
        raise ValueError("positive limit required")
    if conn.in_transaction:
        raise ValueError("finish the active transaction before mining")
    conn.execute("DROP TABLE IF EXISTS temp.pattern_cost")
    conn.execute("""CREATE TEMP TABLE pattern_cost(
        pattern BLOB, original INTEGER, residual INTEGER, example INTEGER)""")
    scanned = refused = 0
    with conn:
        conn.execute("BEGIN")
        rows = conn.execute("""SELECT min(id),record_json FROM declaration
            WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL GROUP BY type_key""")
        for decl_id, data in rows:
            scanned += 1
            try:
                record = ir.DeclRecord.from_json(json.loads(data))
                tree = record.type_tree
                pattern, names = factor(tree)
                if wire(restore(pattern, names)) != wire(tree):
                    raise RuntimeError(f"round trip failed at {decl_id}")
                key = wire([record.universe_count, pattern])
                original = len(wire([record.universe_count, tree]))
                conn.execute("INSERT INTO pattern_cost VALUES(?,?,?,?)",
                             (key, original, len(wire(names)), decl_id))
            except (ValueError, RecursionError):
                refused += 1
        # One JSON line [pattern,[names,...]] versus one line per distinct type.
        best = conn.execute("""SELECT count(*),min(example),max(example),
            sum(original)-sum(residual)-length(pattern)-5 AS gain
            FROM pattern_cost GROUP BY pattern HAVING count(*)>1 AND gain>0
            ORDER BY gain DESC,min(example) LIMIT ?""", (limit,))
        return dict(distinct_types=scanned, refused=refused, candidates=[
            dict(types=n, examples=[a, b], saved_bytes=gain) for n, a, b, gain in best])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", required=True)
    parser.add_argument("--shards")
    parser.add_argument("--package")
    parser.add_argument("--compiler")
    parser.add_argument("--inspect", type=int, help="show pattern and lost names for one active declaration")
    parser.add_argument("--limit", type=int, default=20)
    args = parser.parse_args()
    if args.shards and not (args.package and args.compiler):
        parser.error("--shards requires --package and --compiler")
    conn = _index_schema.connect(args.db)
    try:
        _index_schema.init_db(conn)
        if args.inspect is not None:
            row = conn.execute("""SELECT record_json FROM declaration
                WHERE id=? AND stale=0 AND superseded_by IS NULL AND pending_generation IS NULL""", (args.inspect,)).fetchone()
            if not row:
                parser.error("no active declaration with that ID")
            record = ir.DeclRecord.from_json(json.loads(row[0]))
            pattern, names = factor(record.type_tree)
            result = dict(module=record.module, name=record.name, type_key=ir.type_key(record),
                          pattern=[record.universe_count, pattern], residual=names)
        elif args.shards:
            result = ingest(conn, args.shards, args.package, args.compiler)
        else:
            result = mine(conn, args.limit)
        print(json.dumps(result, sort_keys=True))
    finally:
        conn.close()


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main, keep_rc=False))
