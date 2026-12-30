"""Exact typed expression DAG and partial AbsorbedExpr observation.

IDs are local to one immutable snapshot. The report is never an identity key.
"""
import argparse
from contextlib import closing
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile

from ..infrastructure.corpus import wire
from ..domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA, parse_export_receipts
from ..infrastructure.export_provenance import artifact_set_digest, validate_receipt
from ..domain.module_identity import module_of
from ..domain.ir import CHILD_POS
from ..infrastructure.expr_dag_codec import pack, unpack

from ..infrastructure.export_ir_exe import exporter_command, exporter_identity
ARITY = {"v": 1, "sort": 1, "c": 2, "@": 2, "lam": 3, "pi": 3,
         "let": 4, "proj": 3, "nat": 1, "str": 1}
SCHEMA = """
CREATE TABLE IF NOT EXISTS policy(id INTEGER PRIMARY KEY CHECK(id=1), config BLOB);
CREATE TABLE IF NOT EXISTS artifact(module TEXT PRIMARY KEY, digest TEXT, receipt BLOB);
CREATE TABLE IF NOT EXISTS view_node(id INTEGER PRIMARY KEY, code BLOB UNIQUE);
CREATE TABLE IF NOT EXISTS node(id INTEGER PRIMARY KEY, code BLOB UNIQUE, report INTEGER);
CREATE INDEX IF NOT EXISTS fibers ON node(report);
CREATE TABLE IF NOT EXISTS decl(module TEXT, name TEXT, meta BLOB, ty INTEGER, body INTEGER,
                                PRIMARY KEY(module,name)) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS lookup_name ON decl(name);
"""


def observe(node, reports):
    """Only closed numeric sort levels and the six AbsorbedExpr constructors have a view."""
    if None in reports:
        return None
    tag = node[0]
    if tag == "sort":
        level, n = node[1], 0
        while isinstance(level, list) and len(level) == 2 and level[0] == "s":
            level, n = level[1], n + 1
        return ["sort", n] if level == ["0"] else None
    if tag == "v":
        return ["bvar", node[1]]
    if tag == "c":
        # Injective String representation, even for dotted and numeric components.
        return ["const", wire(node[1]).decode()]
    if tag in ("@", "lam", "pi"):
        return ["app" if tag == "@" else tag, *reports]
    return None


class Archive:
    def __init__(self, db):
        self.db = db
        db.executescript(SCHEMA)
        self.intern = lru_cache(65536)(self._intern)
        self.fetch = lru_cache(65536)(self._fetch)

    def _intern(self, code):
        row = self.db.execute("SELECT id,report FROM node WHERE code=?", (code,)).fetchone()
        if row:
            return row
        node = json.loads(code)
        reports = [self.fetch(node[i])[1] for i in CHILD_POS.get(node[0], ())]
        view = observe(node, reports)
        report = None
        if view is not None:
            key = wire(view)
            self.db.execute("INSERT OR IGNORE INTO view_node(code) VALUES(?)", (key,))
            report, = self.db.execute("SELECT id FROM view_node WHERE code=?", (key,)).fetchone()
        nid = self.db.execute("INSERT INTO node(code,report) VALUES(?,?)",
                              (code, report)).lastrowid
        return nid, report

    def _fetch(self, nid):
        row = self.db.execute("SELECT code,report FROM node WHERE id=?", (nid,)).fetchone()
        if not row:
            raise KeyError(nid)
        code, report = row
        return json.loads(code), report

    def lower(self, tree):
        if (not isinstance(tree, list) or not tree or tree[0] not in ARITY
                or len(tree) != ARITY[tree[0]] + 1):
            raise ValueError("unsupported or malformed exported expression")
        node = tree.copy()
        for i in CHILD_POS.get(node[0], ()):
            node[i] = self.lower(node[i])
        return self.intern(wire(node))[0]

    def expand(self, root):
        if root is None:
            return None
        node = self.fetch(root)[0].copy()
        for i in CHILD_POS.get(node[0], ()):
            if not 0 < node[i] < root:
                raise ValueError("invalid forward edge")
            node[i] = self.expand(node[i])
        return node

    def restore(self, module, name):
        row = self.db.execute("SELECT meta,ty,body FROM decl WHERE module=? AND name=?",
                              (module, name)).fetchone()
        if not row:
            raise KeyError((module, name))
        meta, ty, body = row
        return dict(json.loads(meta), type_tree=self.expand(ty), body_tree=self.expand(body))

    def insert(self, record):
        meta = record.copy()
        ty = self.lower(meta.pop("type_tree"))
        body = meta.pop("body_tree")
        value = None if body is None else self.lower(body)
        key = (meta["module"], meta["name"])
        self.db.execute("INSERT INTO decl VALUES(?,?,?,?,?)", (*key, wire(meta), ty, value))
        # Check the inverse against the actual exported row before committing.
        if self.restore(*key) != record:
            raise ValueError(f"failed inverse at {key}")

    def summary(self):
        def count(sql):
            return self.db.execute(sql).fetchone()[0]
        fibers = """SELECT report, min(id), max(id), count(*) FROM node
                    WHERE report IS NOT NULL GROUP BY report HAVING count(*)>1"""
        example = self.db.execute(fibers + " ORDER BY report LIMIT 1").fetchone()
        return dict(modules=count("SELECT count(*) FROM artifact"),
                    declarations=count("SELECT count(*) FROM decl"),
                    nodes=count("SELECT count(*) FROM node"),
                    residual_only=count("SELECT count(*) FROM node WHERE report IS NULL"),
                    reports=count("SELECT count(*) FROM view_node"),
                    obstructed_reports=count("SELECT count(*) FROM (" + fibers + ")"),
                    witness=example, authority="structural-round-trip-only")

    def address(self, nid):
        """IR1 forget exactly when the current fiber has a unique inverse."""
        _, report = self.fetch(nid)
        if report is None:
            return ["escape", nid]
        ids = self.db.execute("SELECT id FROM node WHERE report=? ORDER BY id LIMIT 2",
                              (report,)).fetchall()
        return ["forget", report] if len(ids) == 1 else ["lift", report, nid]

    def resolve(self, address):
        if address[0] == "forget":
            rows = self.db.execute("SELECT id FROM node WHERE report=? LIMIT 2",
                                   (address[1],)).fetchall()
            if len(rows) != 1:
                raise ValueError("missing or obstructed report")
            nid = rows[0][0]
        else:
            nid = address[-1]
        if self.address(nid) != address:
            raise ValueError("invalid address")
        return self.expand(nid)

    def separate(self, left, right):
        """IR3 child actions and exact head observations. A path is a finite witness."""
        path = []
        while left != right:
            a, b = self.fetch(left)[0], self.fetch(right)[0]
            pos = CHILD_POS.get(a[0], ())
            if a[0] != b[0] or any(a[i] != b[i] for i in range(len(a)) if i not in pos):
                return dict(path=path, left=a, right=b)
            i = next(i for i in pos if a[i] != b[i])
            path.append(i)
            left, right = a[i], b[i]
        return None

    def dependencies(self, module, name):
        """IR4 reachability for recorded constant references, with an open frontier."""
        todo, seen, outside = [(module, name)], set(), set()
        while todo:
            key = todo.pop()
            if key in seen:
                continue
            seen.add(key)
            row = self.db.execute("SELECT meta FROM decl WHERE module=? AND name=?", key).fetchone()
            if not row:
                raise KeyError(key)
            meta = json.loads(row[0])
            for dep in set(meta["deps_type"] + meta["deps_body"]):
                matches = self.db.execute("SELECT module,name FROM decl WHERE name=?",
                                          (dep,)).fetchall()
                if len(matches) != 1:
                    outside.add(dep)
                else:
                    todo.append(matches[0])
        return dict(keep=sorted(seen), unresolved_or_ambiguous=sorted(outside),
                    scope="exported-type-and-body-references-only")

    def coverage(self, inventory):
        """Read a source inventory without importing its source-only evidence."""
        uri = Path(inventory).resolve().as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as source:
            source.execute("BEGIN")
            total = matched = excluded = 0
            missing = []
            for module, status, stale in source.execute(
                    "SELECT json_extract(record_json,'$.module'),classification,stale "
                    "FROM inventory_state ORDER BY path"):
                total += 1
                if stale or status != "ok":
                    excluded += 1
                elif self.db.execute("SELECT 1 FROM artifact WHERE module=?", (module,)).fetchone():
                    matched += 1
                elif len(missing) < 10:
                    missing.append(module)
        return dict(source_rows=total, excluded=excluded, module_name_matches=matched,
                    unmatched=total-excluded-matched, unmatched_examples=missing,
                    source_artifact_provenance="not-verified")


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def batches(root, scan, size):
    if size < 1 or not scan.is_dir() or not scan.is_relative_to(root):
        raise ValueError("positive batch and a directory below module root required")
    group, chars = [], 0
    def fail(error):
        raise error

    import os
    for folder, dirs, files in os.walk(scan, onerror=fail):
        dirs.sort()
        for file in sorted(files):
            if not file.endswith(".olean"):
                continue
            path = Path(folder, file)
            module = module_of(path.relative_to(root).with_suffix(".lean").as_posix())
            width = len(module) + len(str(path)) + 8
            if group and (len(group) == size or chars + width > 14000):
                yield group
                group, chars = [], 0
            # all present shards: a changed .olean.server/.private is a change
            group.append((module, path, artifact_set_digest(path)))
            chars += width
    if group:
        yield group


def consume(archive, group, stream, receipts, compiler, proofs):
    db = archive.db
    try:
        with db:
            db.execute("BEGIN IMMEDIATE")
            for (module, path, digest), receipt in zip(group, receipts, strict=True):
                expected = dict(schema=EXPORT_RECEIPT_SCHEMA, module_identity=module,
                                requested_artifact=str(path), compiler_identity=compiler,
                                module_identity_complete=True, process_outcome="emitted",
                                truncation=False, filtering_policy="skip-internal-and-private",
                                proof_body_policy="included" if proofs else "omitted")
                n = receipt.get("records_emitted")
                check = validate_receipt(receipt, module=module, artifact=path,
                                         proof_policy="included" if proofs else "omitted")
                if (any(wire(receipt.get(k)) != wire(v) for k, v in expected.items())
                        or type(n) is not int or n < 0
                        or digest != artifact_set_digest(path) or check.problems):
                    raise ValueError(f"incompatible or changed artifact: {module}: "
                                     f"{'; '.join(check.problems[:3])}")
                db.execute("INSERT INTO artifact VALUES(?,?,?)", (module, digest, wire(receipt)))
                for _ in range(n):
                    record = json.loads(stream.readline())
                    if record["module"] != module or record["source_file"] != str(path):
                        raise ValueError("wrong module in batch")
                    archive.insert(record)
            if stream.read(1):
                raise ValueError("unaccounted exporter output")
    except BaseException:
        archive.intern.cache_clear()
        archive.fetch.cache_clear()
        raise


def ingest(archive, root, scan, compiler, lean=None, proofs=False, batch=32):
    """`lean=None` runs the native `aleph-export-ir`; a `lean` binary selects
    the interpreted `lean --run ExportIR.lean` (compatibility only)."""
    db = archive.db
    exporter = exporter_command(interpreted=lean is not None, lean_bin=lean)
    ident = exporter_identity(exporter)
    if ident["sha256"] is None:
        raise ValueError(f"exporter not found: {ident['path']}")
    config = wire([1, str(root), compiler, ident["sha256"], proofs])
    with db:
        db.execute("INSERT OR IGNORE INTO policy VALUES(1,?)", (config,))
        if db.execute("SELECT config FROM policy").fetchone()[0] != config:
            raise ValueError("changed root/compiler/exporter/proof policy: use a new snapshot")
    seen = skipped = 0
    for candidates in batches(root, scan, batch):
        group = []
        for module, path, digest in candidates:
            seen += 1
            old = db.execute("SELECT digest FROM artifact WHERE module=?", (module,)).fetchone()
            if old and old != (digest,):
                raise ValueError(f"{module} changed: use a new snapshot")
            if old:
                skipped += 1
            else:
                group.append((module, path, digest))
        if not group:
            continue
        cmd = [*exporter, "--pairs"]
        if proofs:
            cmd.append("--include-proofs")
        for module, path, _ in group:
            cmd.extend([module, str(path)])
        with tempfile.TemporaryFile() as stream:
            proc = subprocess.run(cmd, stdout=stream, stderr=subprocess.PIPE)
            errors = proc.stderr.decode("utf8", "replace")
            if proc.returncode:
                raise RuntimeError(errors[-2000:] or f"export failed at {group[0][0]}")
            stream.seek(0)
            consume(archive, group, stream, parse_export_receipts(errors), compiler, proofs)
    if not seen:
        raise ValueError("no .olean files")
    return {"seen": seen, "skipped": skipped}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--db")
    p.add_argument("--inventory", type=Path)
    p.add_argument("--root", type=Path)
    p.add_argument("--scan", type=Path)
    p.add_argument("--compiler")
    p.add_argument("--lean", default=None,
                   help="run the interpreted exporter with this lean (default: native aleph-export-ir)")
    p.add_argument("--proofs", action="store_true")
    p.add_argument("--batch", type=int, default=32)
    action = p.add_mutually_exclusive_group()
    action.add_argument("--restore", nargs=2, metavar=("MODULE", "NAME"))
    action.add_argument("--dependencies", nargs=2, metavar=("MODULE", "NAME"))
    action.add_argument("--probe", nargs=2, type=int)
    action.add_argument("--pack", type=Path)
    action.add_argument("--unpack", nargs=2, type=Path, metavar=("PACK", "JSONL"))
    a = p.parse_args()
    if a.unpack:
        if a.db or a.root or a.scan or a.compiler or a.inventory:
            p.error("--unpack is standalone")
        with a.unpack[0].open("rb") as src:
            print(json.dumps(write_new(a.unpack[1], lambda out: unpack(src, out))))
        return
    if not a.db:
        p.error("--db required")
    if not a.root and not Path(a.db).is_file():
        p.error("existing archive required for queries")
    if any((a.root, a.scan, a.compiler)) and not all((a.root, a.scan, a.compiler)):
        p.error("supply --root, --scan and --compiler together")
    with closing(sqlite3.connect(a.db)) as db:
        archive = Archive(db)
        result = {}
        if a.root:
            result = ingest(archive, a.root.resolve(), a.scan.resolve(), a.compiler,
                            a.lean, a.proofs, a.batch)
        db.execute("BEGIN")
        if a.restore:
            result = archive.restore(*a.restore)
        elif a.dependencies:
            result = archive.dependencies(*a.dependencies)
        elif a.probe:
            result = dict(addresses=[archive.address(i) for i in a.probe],
                          separating_probe=archive.separate(*a.probe))
        else:
            result.update(archive.summary())
            if a.inventory:
                result["coverage"] = archive.coverage(a.inventory)
            if a.pack:
                result.update(write_new(a.pack, lambda out: pack(archive, out)))
        print(json.dumps(result, sort_keys=True))


def write_new(path, writer):
    with path.open("xb") as out:
        try:
            return writer(out)
        except BaseException:
            out.close()
            path.unlink()
            raise


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main, keep_rc=False))
