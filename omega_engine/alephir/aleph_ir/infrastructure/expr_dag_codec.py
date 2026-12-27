"""Portable grammar for normalized ExportIR rows. No Lean runtime on decode."""
import hashlib
import json
import sqlite3
import zlib
from contextlib import closing
from functools import lru_cache

from ..infrastructure.corpus import wire
from ..domain.ir import CHILD_POS


def canonical(row):
    return json.dumps(row, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True).encode("utf8") + b"\n"


def pack(archive, target):
    """Emit postorder rules and roots. Charge every rule and all row metadata."""
    db = archive.db
    digest = hashlib.sha256()
    raw = packed = raw_z = packed_z = 0
    baseline, grammar = zlib.compressobj(), zlib.compressobj()

    def emit(line):
        nonlocal packed, packed_z
        target.write(line)
        packed += len(line)
        packed_z += len(grammar.compress(line))

    emit(b'["alephir.dag",1]\n')
    for nid, code in db.execute("SELECT id,code FROM node ORDER BY id"):
        emit(b"[" + str(nid).encode() + b"," + code + b"]\n")
    count = 0
    for module, name, meta, ty, body in db.execute(
            "SELECT module,name,meta,ty,body FROM decl ORDER BY module,name"):
        original = canonical(archive.restore(module, name))
        digest.update(original)
        raw += len(original)
        raw_z += len(baseline.compress(original))
        emit(wire(["root", ty, body, json.loads(meta)]) + b"\n")
        count += 1
    emit(wire(["end", count, digest.hexdigest()]) + b"\n")
    return dict(rows=count, expanded_sha256=digest.hexdigest(), raw_bytes=raw,
                grammar_bytes=packed, raw_zlib=raw_z + len(baseline.flush()),
                grammar_zlib=packed_z + len(grammar.flush()))


def unpack(source, target):
    """Decode a trusted pack with disk-backed rules. Reject truncation and drift."""
    if json.loads(source.readline()) != ["alephir.dag", 1]:
        raise ValueError("unknown format")
    with closing(sqlite3.connect("")) as db:
        db.execute("CREATE TABLE rules(id INTEGER PRIMARY KEY, code BLOB)")
        digest = hashlib.sha256()
        count = last = 0

        @lru_cache(65536)
        def expand(nid):
            row = db.execute("SELECT code FROM rules WHERE id=?", (nid,)).fetchone()
            if row is None:
                raise ValueError("unknown node")
            node = json.loads(row[0])
            for pos in CHILD_POS.get(node[0], ()):
                node[pos] = expand(node[pos])
            return node

        for line in source:
            row = json.loads(line)
            if row[0] == "end":
                if row != ["end", count, digest.hexdigest()] or source.read(1):
                    raise ValueError("pack count, checksum or trailing data")
                return dict(rows=count, expanded_sha256=digest.hexdigest())
            if row[0] == "root":
                _, ty, body, meta = row
                record = dict(meta, type_tree=expand(ty),
                              body_tree=None if body is None else expand(body))
                data = canonical(record)
                target.write(data)
                digest.update(data)
                count += 1
            else:
                nid, node = row
                if (count or type(nid) is not int or nid <= last
                        or any(not 0 < node[i] < nid for i in CHILD_POS.get(node[0], ()))):
                    raise ValueError("invalid rule order")
                db.execute("INSERT INTO rules VALUES(?,?)", (nid, wire(node)))
                last = nid
        raise ValueError("missing end record")
