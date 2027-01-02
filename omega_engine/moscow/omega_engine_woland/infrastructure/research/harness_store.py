"""Immutable content-addressed evidence and a durable ordered occurrence journal."""

import hashlib
import json
import sqlite3
import os
import tempfile
from pathlib import Path

from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical, digest
from omega_engine.moscow.operads.domain.autopoiesis.research import HarnessCandidateV1, require_digest


class HarnessStore:
    def __init__(self, root):
        self.root = Path(root).resolve()
        (self.root / "objects").mkdir(parents=True, exist_ok=True)
        with self.db() as db:
            db.execute(
                "CREATE TABLE IF NOT EXISTS events (seq INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL, object TEXT NOT NULL, previous TEXT NOT NULL, seal TEXT NOT NULL)"
            )

    def db(self):
        db = sqlite3.connect(self.root / "journal.sqlite", timeout=30)
        db.execute("PRAGMA synchronous=FULL")
        return db

    def put(self, raw):
        if type(raw) is not bytes:
            raise TypeError("EXACT_BYTES_REQUIRED")
        key = hashlib.sha256(raw).hexdigest()
        path = self.root / "objects" / key
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(
                dir=path.parent, prefix=".pending-", delete=False
            ) as out:
                temporary = Path(out.name)
                out.write(raw)
                out.flush()
                os.fsync(out.fileno())
            os.link(temporary, path)
        except FileExistsError:
            if self.get(key) != raw:
                raise ValueError("OBJECT_COLLISION")
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
        return key

    def get(self, key):
        require_digest(key)
        raw = (self.root / "objects" / key).read_bytes()
        if hashlib.sha256(raw).hexdigest() != key:
            raise ValueError("EVIDENCE_DIGEST_MISMATCH")
        return raw

    def record(self, name, value):
        key = self.put(canonical(value))
        with self.db() as db:
            db.execute("BEGIN IMMEDIATE")
            old = db.execute("SELECT object FROM events WHERE name=?", (name,)).fetchone()
            if old:
                if old[0] != key:
                    raise ValueError("OCCURRENCE_CONFLICT")
                return key
            previous = db.execute("SELECT seal FROM events ORDER BY seq DESC LIMIT 1").fetchone()
            previous = previous[0] if previous else digest({"genesis": "harness-campaign-v1"})
            seal = digest({"name": name, "object": key, "previous": previous})
            db.execute(
                "INSERT INTO events(name,object,previous,seal) VALUES(?,?,?,?)",
                (name, key, previous, seal),
            )
        return key

    def lookup(self, name):
        with self.db() as db:
            row = db.execute("SELECT object FROM events WHERE name=?", (name,)).fetchone()
        return None if row is None else json.loads(self.get(row[0]))

    def events(self):
        with self.db() as db:
            rows = db.execute(
                "SELECT seq,name,object,previous,seal FROM events ORDER BY seq"
            ).fetchall()
        previous = digest({"genesis": "harness-campaign-v1"})
        for seq, name, key, prev, seal in rows:
            if prev != previous or seal != digest({"name": name, "object": key, "previous": prev}):
                raise ValueError("JOURNAL_CHAIN_MISMATCH")
            self.get(key)
            previous = seal
            yield {"sequence": seq, "name": name, "object": key, "seal": seal}

    def retain(self, candidate):
        key = self.put(canonical(candidate.to_dict()))
        if key != candidate.candidate_id:
            raise ValueError("CANDIDATE_ID_MISMATCH")
        return key

    def load(self, candidate_id):
        candidate = HarnessCandidateV1.from_dict(json.loads(self.get(candidate_id)))
        if candidate.candidate_id != candidate_id:
            raise ValueError("CANDIDATE_BYTES_CHANGED")
        return candidate
