"""Incremental source inventory: streaming walk, digests, resume/invalidate.

Design target ~185k files: os.walk generator, one file in memory at a time,
state in SQLite, bounded batches. Classification: ok | missing |
unsupported | unscanned (known but not yet processed in this pass).
Pinned toolchain (what the source declares) and checked toolchain (what we
actually ran) are distinct fields; mismatch => unsupported, never silently ok.

Scan separates discovery, immediate invalidation, and bounded reprocessing:
  pass 1 (discovery): walk every source under the root, record
    path/digest/module/imports in a temp table. Discovery always covers
    the whole root -- ``batch`` never limits it -- so a scan that returns
    holds a complete snapshot for that root. A scan that cannot complete
    discovery (root missing/not a directory, walk or read error) raises
    before touching stored records, so unscanned paths are never falsely
    deleted. (The snapshot is not atomic against concurrent mutation of
    the tree during the walk; each digest is as read.)
  pass 2 (immediate invalidation + deletion reconciliation, unbounded):
    every discovered record whose resume key mismatches the current
    environment is demoted in the stored record at once -- classification
    ``unscanned``, ``stale=True`` with a ``stale_reason``, compile and
    extraction statuses reset -- however small ``batch`` is. Previously
    known paths absent from the complete snapshot become ``missing`` /
    stale (deleted sources are never retained as valid, with or without
    an explicit ``expected`` list). New paths beyond the batch get an
    ``unscanned``/stale placeholder record. This pass commits before
    reprocessing, so a crash during reprocessing cannot resurrect stale
    evidence as current.
  pass 3 (bounded reprocessing): at most ``batch`` pending records are
    (re)classified this pass, clearing ``stale``; call again to converge.
    ``batch`` bounds only this pass (and the compile/extraction work it
    gates), never invalidation or reconciliation.

The inventory DB is scoped to one root, identified by ``root_id`` (hash of
the canonical root path) on each record. Deletion reconciliation applies
only to absent records of the scanned root (legacy records without a
``root_id`` are treated as in scope); absent records from another root
are out of scope and left untouched for the index layer to distinguish
by ``root_id``. Do not share one DB across roots: paths are root-relative.

The scan root is the tree that is walked. The Lean module root may be an
ancestor of that tree. Module identity is the path from the module root,
with each directory and the filename stem as one component. A stem that
contains ``.`` stays one component (``Aleph/0.8.1.0.0.FiniteReportIR.lean``
is ``Aleph.«0.8.1.0.0.FiniteReportIR»``). ``package`` is resume-key
metadata. It is not a module prefix. ``component_boundary.display`` still
joins component text and drops quoting; closure lookup does not use that
display. An import is resolved only when exactly one discovered ``.lean``
file has that identity. A unique path suffix is not a match. Ambiguous,
external, missing, and unsupported imports leave the closure incomplete.
``closure_certificate`` is empty unless ``closure_status`` is ``complete``.
Acyclic resolved imports use a memoized fingerprint
``h(v) = H(dep-fp/v1, s(v), sort{(u, h(u))})``. The version is part of
the preimage and is stored on ``closure_digest_version``. Completeness
is ``closure_status``, not a bit hidden in the digest. Cycles are not
given that acyclic formula.

Import facts are syntactic header extraction (``IMPORT_PARSER_VERSION``),
not elaborator verification: classification ``ok`` means inventoried,
not compiled, and a recorded import means the header grammar names the
module.  Any import-parse anomaly makes the closure incomplete.
A parser-version change is a resume-key mismatch, so records parsed
under an older grammar reprocess once instead of resuming on stale facts.

Resume key: a stored record is skipped only if ALL of source sha256,
repository revision, package, pinned toolchain, checked toolchain, parsed
imports, import closure digest, module, and root match the current scan,
its classification is terminal (ok|unsupported), and it is not stale.
Any difference invalidates as in pass 2. In particular a toolchain change
or a dependency source change (which changes importers' closure digests)
never leaves a stale ok, and reverting the environment before
reprocessing does not silently restore ok -- the record stays stale
until pass 3 reclassifies it. Demoted/missing records retain their last
known module/digest/imports so the index layer can invalidate derived
evidence; inventory itself is standalone and does not touch the index.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, sqlite3, sys, time
from dataclasses import dataclass, field, asdict, fields
from typing import Iterator, Optional

# A module-name component is either a plain identifier or a quoted
# identifier «...» (Lean allows e.g. import Aleph.«foo-bar»).  A plain
# component starts with a letter/underscore (not a digit or apostrophe:
# ``import Foo.123`` and ``import Foo.'Bar`` are Lean parse errors) and
# may end in ?/! suffixes (``import Foo?`` names module ``Foo?``).
from ..domain.module_identity import (
    ArtifactReuse,
    DEPENDENCY_FINGERPRINT_VERSION,
    FingerprintGraphResult,
    FingerprintNode,
    FingerprintValue,
    IMPORT_PARSER_VERSION,
    SourceRecord,
    _ARTIFACT_PROVENANCE,
    _BODY_COMMANDS,
    _COMPONENT,
    _HeaderTokens,
    _MODIFIERS,
    _MODULE_NAME,
    _PLAIN_COMPONENT,
    _TERMINAL,
    _tarjan,
    canon_module,
    components_from_relpath,
    decide_artifact_reuse,
    dependency_fingerprint,
    display_module,
    fingerprint_dependencies,
    git_blob_digest,
    inventory_path,
    module_components,
    module_of,
    parse_import_facts,
    parse_imports,
)

def module_root_pair(scan_root: str, module_root: str = "") -> tuple:
    """Real paths ``(scan_root, module_root)``. The module root contains
    the scan root. An empty module root means the scan root itself."""
    scan_real = os.path.realpath(scan_root)
    mod_real = os.path.realpath(module_root) if module_root else scan_real
    try:
        common = os.path.normcase(os.path.commonpath([
            os.path.normcase(scan_real), os.path.normcase(mod_real)]))
    except ValueError as exc:
        raise ValueError(
            "module_root must contain the scan root; "
            f"{scan_real} is not under {mod_real}") from exc
    if common != os.path.normcase(mod_real):
        raise ValueError(
            "module_root must contain the scan root; "
            f"{scan_real} is not under {mod_real}")
    return scan_real, mod_real

def root_id_of(root: str) -> str:
    return hashlib.sha256(os.path.realpath(root).encode()).hexdigest()

_RECORD_FIELDS = {f.name for f in fields(SourceRecord)}

def _record_from_dict(data: dict, path: Optional[str] = None) -> SourceRecord:
    """Build a record from stored JSON, tolerating legacy records that
    predate newer fields and ignoring unknown fields."""
    kw = {k: v for k, v in data.items() if k in _RECORD_FIELDS}
    if path is not None:
        kw["path"] = path
    kw.setdefault("path", "")
    if not isinstance(kw.get("imports", []), list):
        kw["imports"] = []
    if not isinstance(kw.get("import_modifiers", {}), dict):
        kw["import_modifiers"] = {}
    if not isinstance(kw.get("non_lean_imports", []), list):
        kw["non_lean_imports"] = []
    if not isinstance(kw.get("import_parse_anomalies", 0), int):
        kw["import_parse_anomalies"] = 0
    if not isinstance(kw.get("closure_incomplete_reasons", []), list):
        kw["closure_incomplete_reasons"] = []
    kw["verified_provenance"] = bool(kw.get("verified_provenance", False))
    if not isinstance(kw.get("size", 0), int):
        kw["size"] = 0
    kw["stale"] = bool(kw.get(
        "stale", kw.get("classification") not in _TERMINAL))
    return SourceRecord(**kw)

class Inventory:
    def __init__(self, db_path: str):
        self.db_path = os.path.abspath(db_path)
        self.conn = sqlite3.connect(db_path)
        self._mod_real = ""
        self._hit_cache = {}
        self._fp = None
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS inventory_state(
            path TEXT PRIMARY KEY, sha256 TEXT, classification TEXT,
            record_json TEXT, updated REAL,
            stale INTEGER NOT NULL DEFAULT 0)""")
        cols = {r[1] for r in
                self.conn.execute("PRAGMA table_info(inventory_state)")}
        if "stale" not in cols:  # pre-IR003 DB: add queryable stale flag
            self.conn.execute(
                "ALTER TABLE inventory_state "
                "ADD COLUMN stale INTEGER NOT NULL DEFAULT 0")
        self.conn.commit()

    def close(self):
        self.conn.close()

    def _known(self, path: str):
        """(record dict | None if unknown | {} if corrupt/legacy-broken,
        classification column | None, needs_backfill). Legacy dicts are
        normalized with stale/stale_reason/root_id defaults."""
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT classification, record_json FROM inventory_state "
            "WHERE path=?", (path,)).fetchone()
        if not row:
            return None, None, False
        try:
            data = json.loads(row[1])
        except (ValueError, TypeError):
            return {}, row[0], False  # corrupt: matches nothing
        if not isinstance(data, dict):
            return {}, row[0], False
        backfill = any(k not in data
                       for k in ("stale", "stale_reason", "root_id"))
        data.setdefault("stale",
                        data.get("classification") not in _TERMINAL)
        data.setdefault("stale_reason", "")
        data.setdefault("root_id", "")
        return data, row[0], backfill or not data["root_id"]

    def _store(self, rec: SourceRecord):
        self.conn.execute(
            "INSERT INTO inventory_state"
            "(path,sha256,classification,record_json,updated,stale) "
            "VALUES(?,?,?,?,?,?) "
            "ON CONFLICT(path) DO UPDATE SET sha256=excluded.sha256,"
            "classification=excluded.classification,"
            "record_json=excluded.record_json,updated=excluded.updated,"
            "stale=excluded.stale",
            (rec.path, rec.sha256, rec.classification,
             json.dumps(asdict(rec)), time.time(), int(rec.stale)))

    def mark(self, path: str, compile_status=None, extraction_status=None):
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        if not row:
            raise KeyError(path)
        rec = _record_from_dict(json.loads(row[0]), path)
        if "ok" in (compile_status, extraction_status) and (
                rec.stale or rec.classification != "ok"):
            raise ValueError(
                f"refusing to mark {path} ok: classification="
                f"{rec.classification} stale={rec.stale} "
                f"({rec.stale_reason or 'not current'}); reprocess first")
        if compile_status: rec.compile_status = compile_status
        if extraction_status: rec.extraction_status = extraction_status
        self._store(rec)
        self.conn.commit()

    def get(self, path: str) -> Optional[SourceRecord]:
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        return _record_from_dict(json.loads(row[0]), path) if row else None

    def counts(self) -> dict:
        return dict(self.conn.execute(
            "SELECT classification, COUNT(*) FROM inventory_state GROUP BY 1"))

    def _identity_paths(self, key: str) -> list:
        cached = self._hit_cache.get(key)
        if cached is not None:
            return cached
        hits = [row[0] for row in self.conn.execute(
            "SELECT path FROM discovery WHERE module_canon=? ORDER BY path",
            (key,))]
        self._hit_cache[key] = hits
        return hits

    def _import_status(self, raw: str) -> str:
        """Classify one import against discovery.

        ``resolved`` is exactly one ``.lean`` path with that identity.
        ``ambiguous`` is more than one path. ``unsupported`` is a unique
        non-``.lean`` path. Otherwise the name denotes one path under the
        module root: a present file outside this scan is ``external``, a
        hole in an owned first-component directory is ``missing``, and
        every other miss is ``external``. No path suffix is consulted.
        """
        key = canon_module(raw)
        hits = self._identity_paths(key)
        if len(hits) > 1:
            return "ambiguous"
        if len(hits) == 1:
            if hits[0].lower().endswith(".lean"):
                return "resolved"
            return "unsupported"
        comps = module_components(key)
        if not comps or not self._mod_real:
            return "unsupported" if not comps else "external"
        denoted = os.path.join(self._mod_real, *comps) + ".lean"
        if os.path.isfile(denoted):
            return "external"
        owned = os.path.isdir(os.path.join(self._mod_real, comps[0]))
        return "missing" if owned else "external"

    def resolution_counts(self) -> dict:
        """Import edges against the latest discovery snapshot.

        ``package`` is not consulted. A unique path suffix is not a hit.
        Requires ``scan`` to have completed discovery on this connection.
        """
        buckets = {
            "resolved": 0, "ambiguous": 0, "external": 0,
            "missing": 0, "unsupported": 0,
        }
        unresolved_names = set()
        non_lean = 0
        for imports_json, side_json in self.conn.execute(
                "SELECT imports_json, side_imports_json FROM discovery"):
            for _raw in json.loads(side_json):
                non_lean += 1
            for raw in json.loads(imports_json):
                status = self._import_status(raw)
                buckets[status] += 1
                if status != "resolved":
                    unresolved_names.add(canon_module(raw))
        duplicates = self.conn.execute(
            "SELECT COUNT(*) FROM ("
            "SELECT module_canon FROM discovery GROUP BY module_canon "
            "HAVING COUNT(*) > 1)").fetchone()[0]
        certificates = 0
        for (blob,) in self.conn.execute(
                "SELECT record_json FROM inventory_state"):
            try:
                rec = json.loads(blob)
            except (ValueError, TypeError):
                continue
            if not isinstance(rec, dict):
                continue
            certified = bool(rec.get("closure_certificate"))
            complete = rec.get("closure_status") == "complete"
            if certified and not complete:
                raise ValueError(
                    "incomplete closure cannot receive a "
                    "complete-closure certificate")
            if complete and certified:
                certificates += 1
        unresolved = (buckets["ambiguous"] + buckets["external"]
                      + buckets["missing"] + buckets["unsupported"])
        return {
            "resolved_import_edges": buckets["resolved"],
            "ambiguous_import_edges": buckets["ambiguous"],
            "external_import_edges": buckets["external"],
            "missing_import_edges": buckets["missing"],
            "unsupported_import_edges": buckets["unsupported"],
            "non_lean_import_edges": non_lean,
            "unresolved_import_edges": unresolved,
            "unresolved_module_names": len(unresolved_names),
            "duplicate_module_identities": duplicates,
            "complete_closure_certificates": certificates,
        }

    @staticmethod
    def _import_columns(data: bytes, is_lean: bool) -> tuple:
        """Graph JSON, side JSON, modifier JSON, and the anomaly count.

        Import lines in a non-Lean file are a side record. They stay out
        of the Lean graph and out of ``dep-fp/v1``. A Lean file keeps
        every parsed target in the graph. Modifiers are stored beside
        that graph and are not a fingerprint input.
        """
        targets, modifiers, anomalies = parse_import_facts(
            data.decode("utf-8", "replace"), lean_header_only=is_lean)
        if is_lean:
            graph, side = targets, []
        else:
            graph, side = [], targets
        return (
            json.dumps(graph),
            json.dumps(side),
            json.dumps(modifiers, sort_keys=True),
            anomalies,
        )

    def _discover(self, root: str, module_root: str = "") -> int:
        """Pass 1: record every source's digest/module/imports in a temp
        table. Makes no classification or resume decisions, so later
        passes see the complete dependency graph and the complete path
        set regardless of walk order or batch. Raises on any walk/read
        error: an incomplete snapshot must never reconcile deletions.

        ``module`` is the path from ``module_root`` (default: the scan
        root), not a prefix taken from ``package``. ``imports_json`` is
        the Lean graph only.
        """
        self.conn.execute("DROP TABLE IF EXISTS temp.discovery")
        self.conn.execute("""CREATE TEMP TABLE discovery(
            path TEXT PRIMARY KEY, sha256 TEXT, git_blob TEXT, module TEXT,
            module_canon TEXT, imports_json TEXT, size INTEGER,
            side_imports_json TEXT, modifiers_json TEXT,
            anomaly_count INTEGER)""")
        seen = 0
        scan_real, mod_real = module_root_pair(root, module_root)
        self._mod_real = mod_real
        self._hit_cache = {}
        self._fp = None
        db_real = os.path.realpath(self.db_path)
        own_state = {db_real, db_real + "-wal", db_real + "-shm"}
        try:
            for rel_os in self._walk(root):
                if os.path.join(scan_real, rel_os) in own_state:
                    continue  # never inventory our own state DB
                rel = inventory_path(rel_os)
                with open(os.path.join(root, rel_os), "rb") as fh:
                    data = fh.read()
                mod_rel = os.path.relpath(
                    os.path.join(scan_real, rel_os), mod_real)
                module = module_of(mod_rel)
                graph, side, modifiers, anomalies = self._import_columns(
                    data, rel.lower().endswith(".lean"))
                self.conn.execute(
                    "INSERT INTO discovery(path, sha256, git_blob, module, "
                    "module_canon, imports_json, size, side_imports_json, "
                    "modifiers_json, anomaly_count) "
                    "VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (rel, hashlib.sha256(data).hexdigest(),
                     git_blob_digest(data), module, canon_module(module),
                     graph, len(data), side, modifiers, anomalies))
                seen += 1
            self.conn.execute(
                "CREATE INDEX discovery_module ON discovery(module_canon)")
            self._hit_cache = {}
            self._refresh_fingerprints()
            self.conn.commit()
        except Exception:
            # A partial walk is not a snapshot. Roll it back so pass 2
            # cannot mark files this walk never reached as deleted.
            self.conn.rollback()
            self._fp = None
            self._hit_cache = {}
            raise
        return seen

    def _refresh_fingerprints(self) -> FingerprintGraphResult:
        """One memoized fingerprint pass over the discovery snapshot.

        ``imports_json`` is the Lean graph. Side imports and modifiers
        are not inputs to ``dep-fp/v1``.
        """
        rows = self.conn.execute(
            "SELECT path, sha256, imports_json, anomaly_count "
            "FROM discovery")
        nodes = {}
        for path, sha, imports_json, anomalies in rows:
            edges = []
            for raw in json.loads(imports_json):
                status = self._import_status(raw)
                target = None
                if status == "resolved":
                    hits = self._identity_paths(canon_module(raw))
                    lean_hits = [hit for hit in hits
                                 if str(hit).lower().endswith(".lean")]
                    if len(lean_hits) == 1:
                        target = lean_hits[0]
                    else:
                        status = "ambiguous"
                edges.append((canon_module(raw), status, target))
            nodes[path] = FingerprintNode(
                source_digest=sha, edges=tuple(edges),
                certifiable=str(path).lower().endswith(".lean"),
                incomplete_reasons=(("import-parse-anomaly",)
                                    if anomalies else ()))
        self._fp = fingerprint_dependencies(nodes)
        return self._fp

    def _stored_closure(self, rel: str, imports: list) -> tuple:
        """``(fingerprint, certificate, status, reasons)`` for ``rel``.

        ``imports`` is the discovery list already folded into the graph.
        The certificate is empty unless ``status`` is ``complete``.
        """
        del imports
        if self._fp is None or rel not in self._fp.values:
            self._refresh_fingerprints()
        value = self._fp.values[rel]
        if value.status == "complete" and value.certificate != value.fingerprint:
            raise ValueError(
                "complete-closure certificate must equal its fingerprint")
        if value.status != "complete" and value.certificate:
            raise ValueError(
                "incomplete closure cannot receive a "
                "complete-closure certificate")
        return (value.fingerprint, value.certificate, value.status,
                list(value.reasons))

    @staticmethod
    def _mismatch_reasons(known: Optional[dict], *, sha256, repo_revision,
                          package, pinned_toolchain, checked_toolchain,
                          imports, closure_digest, module=None,
                          root_id="", closure_status=None,
                          closure_certificate=None,
                          closure_digest_version=None,
                          closure_incomplete_reasons=None,
                          import_modifiers=None,
                          non_lean_imports=None,
                          import_parse_anomalies=None,
                          import_parser_version=None) -> list:
        """Resume-key components that differ from the current scan.
        Empty means the stored record may be skipped as current.
        A ``None`` current value is not compared, so an old caller does
        not invalidate every row. The scan passes the three import facts.
        """
        if not known:
            return ["corrupt_record"] if known is not None else ["unprocessed"]
        reasons = []
        for name, current in (
                ("sha256", sha256), ("repo_revision", repo_revision),
                ("package", package),
                ("pinned_toolchain", pinned_toolchain),
                ("checked_toolchain", checked_toolchain),
                ("imports", imports),
                ("import_modifiers", import_modifiers),
                ("non_lean_imports", non_lean_imports),
                ("import_parse_anomalies", import_parse_anomalies),
                ("import_parser_version", import_parser_version),
                ("import_closure_digest", closure_digest),
                ("closure_status", closure_status),
                ("closure_certificate", closure_certificate),
                ("closure_digest_version", closure_digest_version),
                ("closure_incomplete_reasons", closure_incomplete_reasons),
                ("module", module)):
            if name in ("imports", "closure_incomplete_reasons",
                        "non_lean_imports"):
                default = []
            elif name == "import_modifiers":
                default = {}
            elif name == "import_parse_anomalies":
                default = 0
            else:
                default = ""
            if current is not None and known.get(name, default) != current:
                reasons.append(name)
        if root_id and known.get("root_id", "") not in ("", root_id):
            reasons.append("root_id")
        if known.get("classification") not in _TERMINAL:
            reasons.append("classification:" + str(known.get("classification")))
        if known.get("stale", known.get("classification") not in _TERMINAL):
            reasons.append("stale")
        return reasons

    @staticmethod
    def _was_current(known: Optional[dict], classification_col) -> bool:
        """Was this record exposed as current evidence before this scan?
        A terminal classification counts even if a stale flag was also
        set inconsistently; corrupt JSON counts by its column."""
        if known is None:
            return False
        if not known:
            return classification_col in _TERMINAL
        return known.get("classification") in _TERMINAL

    def scan(self, root: str, *, repo_revision="", package="",
             pinned_toolchain="", checked_toolchain="",
             module_root: str = "",
             batch: Optional[int] = None, expected: Optional[list] = None) -> dict:
        """One pass: complete discovery, unbounded immediate invalidation
        and deletion reconciliation, then at most ``batch`` records
        reprocessed (``batch=None``: all; ``batch=0``: none, but stale
        marking and deletion reconciliation still happen). Idempotent:
        records whose full resume key is unchanged are skipped. Returns
        per-scan stats: seen/processed/skipped/invalidated (records that
        stopped being current this scan)/missing (absent known or
        expected paths observed)/deleted (newly missing)/unsupported
        (processed this scan)/stale_pending == remaining_estimate
        (discovered records still awaiting reprocessing)/
        discovery_complete/root_id. Call again to resume after a batch
        limit; scans converge. Raises if discovery cannot complete."""
        if batch is not None and (isinstance(batch, bool)
                                  or not isinstance(batch, int)
                                  or batch < 0):
            raise ValueError("batch must be an int >= 0 or None")
        if not os.path.exists(root):
            raise FileNotFoundError(root)
        if not os.path.isdir(root):
            raise NotADirectoryError(root)
        scan_real, mod_real = module_root_pair(root, module_root)

        def module_at(rel: str) -> str:
            return module_of(os.path.relpath(
                os.path.join(scan_real, rel), mod_real))

        rid = root_id_of(root)
        stats = dict(seen=0, processed=0, skipped=0, invalidated=0,
                     missing=0, deleted=0, unsupported=0,
                     stale_pending=0, remaining_estimate=None,
                     discovery_complete=True, root_id=rid,
                     dependency_fingerprint_version=
                     DEPENDENCY_FINGERPRINT_VERSION,
                     import_parser_version=IMPORT_PARSER_VERSION,
                     import_extraction="syntactic-header-parse; "
                     "not elaborator-verified")
        toolchain_mismatch = bool(pinned_toolchain and checked_toolchain
                                  and pinned_toolchain != checked_toolchain)
        stats["seen"] = self._discover(root, module_root)
        if self._fp is None:
            stats["dependency_edge_visits"] = None
            stats["dependency_node_computations"] = None
        else:
            stats["dependency_edge_visits"] = self._fp.edge_visits
            stats["dependency_node_computations"] = self._fp.node_computations

        def snapshot(rel, sha, blob, module, imports, closure, size,
                     classification, stale, reason, certificate, cstatus,
                     creasons, modifiers=None, side=None, anomalies=0):
            if cstatus != "complete" and certificate:
                raise ValueError(
                    "incomplete closure cannot receive a "
                    "complete-closure certificate")
            if cstatus == "complete" and certificate != closure:
                raise ValueError(
                    "complete-closure certificate must equal its fingerprint")
            return SourceRecord(
                path=rel, repo_revision=repo_revision, git_blob=blob,
                sha256=sha, package=package, module=module,
                pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain, imports=imports,
                import_modifiers=dict(modifiers or {}),
                non_lean_imports=list(side or []),
                import_parse_anomalies=int(anomalies or 0),
                import_parser_version=IMPORT_PARSER_VERSION,
                import_closure_digest=closure,
                closure_certificate=certificate, closure_status=cstatus,
                closure_digest_version=DEPENDENCY_FINGERPRINT_VERSION,
                closure_incomplete_reasons=list(creasons),
                classification=classification,
                size=size, root_id=rid, stale=stale, stale_reason=reason)

        # Pass 2a: immediate invalidation sweep over the complete
        # snapshot. Every mismatched/new record is stored stale now;
        # batch does not apply here.
        self.conn.execute("DROP TABLE IF EXISTS temp.pending")
        self.conn.execute("""CREATE TEMP TABLE pending(
            path TEXT PRIMARY KEY, closure_digest TEXT)""")
        writes = 0
        rows = self.conn.execute(
            "SELECT path, sha256, git_blob, module, imports_json, size, "
            "side_imports_json, modifiers_json, anomaly_count "
            "FROM discovery ORDER BY path")
        for (rel, sha, blob, module, imports_json, size, side_json,
             modifiers_json, anomalies) in rows:
            imports = json.loads(imports_json)
            side = json.loads(side_json)
            modifiers = json.loads(modifiers_json)
            closure, certificate, cstatus, creasons = self._stored_closure(
                rel, imports)
            known, col_class, backfill = self._known(rel)
            if known is None:
                self._store(snapshot(rel, sha, blob, module, imports,
                                     closure, size, "unscanned", True,
                                     "unprocessed", "", "incomplete", [],
                                     modifiers, side, anomalies))
                self.conn.execute("INSERT INTO pending VALUES(?,?)",
                                  (rel, closure))
                writes += 1
            else:
                reasons = self._mismatch_reasons(
                    known, sha256=sha, repo_revision=repo_revision,
                    package=package, pinned_toolchain=pinned_toolchain,
                    checked_toolchain=checked_toolchain, imports=imports,
                    closure_digest=closure, module=module, root_id=rid,
                    closure_status=cstatus,
                    closure_certificate=certificate,
                    closure_digest_version=DEPENDENCY_FINGERPRINT_VERSION,
                    closure_incomplete_reasons=creasons,
                    import_modifiers=modifiers,
                    non_lean_imports=side,
                    import_parse_anomalies=anomalies,
                    import_parser_version=IMPORT_PARSER_VERSION)
                if not reasons:
                    stats["skipped"] += 1
                    if backfill:  # legacy record: fill root_id/stale fields
                        rec = _record_from_dict(known, rel)
                        rec.root_id = rid
                        self._store(rec)
                        writes += 1
                    continue
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
                self.conn.execute("INSERT INTO pending VALUES(?,?)",
                                  (rel, closure))
                if not known:  # corrupt record: no identity to retain
                    self._store(snapshot(rel, sha, blob, module, imports,
                                         closure, size, "unscanned", True,
                                         "corrupt_record", "", "incomplete",
                                         [], modifiers, side, anomalies))
                else:
                    # Demote, retaining last-known identity/environment
                    # for derived-evidence invalidation downstream.
                    rec = _record_from_dict(known, rel)
                    substantive = [r for r in reasons
                                   if r != "stale"
                                   and not r.startswith("classification:")]
                    if substantive:
                        rec.stale_reason = ("resume_key_mismatch:"
                                            + ",".join(substantive))
                    elif known.get("classification") == "missing":
                        rec.stale_reason = "stale_pending:reappeared"
                    elif not rec.stale_reason:
                        rec.stale_reason = "stale_pending"
                    rec.classification = "unscanned"
                    rec.stale = True
                    rec.compile_status = "not_attempted"
                    rec.extraction_status = "not_attempted"
                    rec.verified_provenance = False
                    if rec.extraction_provenance == "verified":
                        rec.extraction_provenance = ""
                    rec.closure_certificate = ""
                    rec.closure_status = "incomplete"
                    if not rec.root_id:
                        rec.root_id = rid
                    self._store(rec)
                writes += 1
            if writes % 500 == 0:
                self.conn.commit()

        # Pass 2b: deletion reconciliation against the complete
        # snapshot, same root scope only. Absent previously known paths
        # become missing/stale; no explicit `expected` needed.
        self.conn.execute("DROP TABLE IF EXISTS temp.absent")
        self.conn.execute("CREATE TEMP TABLE absent(path TEXT PRIMARY KEY)")
        self.conn.execute(
            "INSERT INTO absent SELECT path FROM inventory_state "
            "WHERE path NOT IN (SELECT path FROM discovery)")
        for (rel,) in self.conn.execute(
                "SELECT path FROM absent ORDER BY path"):
            known, col_class, _ = self._known(rel)
            if known and known.get("root_id", "") not in ("", rid):
                continue  # another root's record: out of scope
            stats["missing"] += 1
            was_missing = (col_class == "missing" if not known
                           else known.get("classification") == "missing")
            if not was_missing:
                stats["deleted"] += 1
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
            if not known:  # corrupt record for a vanished path
                rec = SourceRecord(path=rel, module=module_at(rel),
                                   root_id=rid, classification="missing",
                                   stale=True, stale_reason="deleted")
            else:
                rec = _record_from_dict(known, rel)
                rec.classification = "missing"
                rec.stale = True
                rec.compile_status = "not_attempted"
                rec.extraction_status = "not_attempted"
                if not was_missing or not rec.stale_reason:
                    rec.stale_reason = "deleted"
                if not rec.root_id:
                    rec.root_id = rid
            self._store(rec)
            writes += 1
            if writes % 500 == 0:
                self.conn.commit()

        # Expected-but-absent paths not already reconciled above.
        for rel in dict.fromkeys(inventory_path(p)
                                 for p in (expected or [])):
            if self.conn.execute(
                    "SELECT 1 FROM discovery WHERE path=?", (rel,)).fetchone() \
                    or os.path.exists(os.path.join(root, rel)):
                continue
            known, col_class, _ = self._known(rel)
            if known and known.get("root_id", "") in ("", rid):
                continue  # absent known path: counted in pass 2b
            stats["missing"] += 1
            if known is not None and col_class != "missing":
                # Explicitly expected in this root but held under
                # another root's scope: it is missing here.
                stats["deleted"] += 1
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
            self._store(SourceRecord(
                path=rel, repo_revision=repo_revision, package=package,
                module=module_at(rel), pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain,
                classification="missing", root_id=rid, stale=True,
                stale_reason="expected_missing"))
        # Invalidation/reconciliation durable before bounded reprocessing.
        self.conn.commit()

        # Pass 3: bounded reprocessing of pending records only.
        pending_total = self.conn.execute(
            "SELECT COUNT(*) FROM pending").fetchone()[0]
        limit = "" if batch is None else f" LIMIT {int(batch)}"
        rows = self.conn.execute(
            "SELECT d.path, d.sha256, d.git_blob, d.module, "
            "d.imports_json, d.size, d.side_imports_json, "
            "d.modifiers_json, d.anomaly_count, p.closure_digest "
            "FROM pending p JOIN discovery d ON d.path = p.path "
            "ORDER BY d.path" + limit)
        for (rel, sha, blob, module, imports_json, size, side_json,
             modifiers_json, anomalies, _pending) in rows:
            imports = json.loads(imports_json)
            closure, certificate, cstatus, creasons = self._stored_closure(
                rel, imports)
            rec = snapshot(rel, sha, blob, module, imports,
                           closure, size, "ok", False, "",
                           certificate, cstatus, creasons,
                           json.loads(modifiers_json), json.loads(side_json),
                           anomalies)
            if not rel.endswith(".lean") or toolchain_mismatch:
                rec.classification = "unsupported"
                stats["unsupported"] += 1
            self._store(rec)
            stats["processed"] += 1
            if stats["processed"] % 500 == 0:
                self.conn.commit()
        stats["stale_pending"] = pending_total - stats["processed"]
        stats["remaining_estimate"] = stats["stale_pending"]
        self.conn.commit()
        return stats

    @staticmethod
    def _walk(root: str) -> Iterator[str]:
        def _raise(err):
            raise err
        for dirpath, dirnames, filenames in os.walk(root, onerror=_raise):
            dirnames.sort()
            for fn in sorted(filenames):
                yield os.path.relpath(os.path.join(dirpath, fn), root)

    def note_artifact_reuse(self, path, **kwargs):
        """Record reuse for one source. Does not touch other rows.

        Verified provenance is never copied from a sibling. A stale or
        non-ok record cannot receive it. Refusing reuse does not delete
        the inventory database.
        """
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?",
            (path,)).fetchone()
        if not row:
            raise KeyError(path)
        rec = _record_from_dict(json.loads(row[0]), path)
        decision = decide_artifact_reuse(**kwargs)
        if decision.provenance == "verified" and (
                rec.stale or rec.classification != "ok"):
            decision = ArtifactReuse(
                True, "exploratory",
                tuple(decision.reasons) + ("record-not-current",))
        rec.extraction_provenance = decision.provenance
        rec.verified_provenance = decision.provenance == "verified"
        if decision.provenance == "refused":
            rec.extraction_status = "not_attempted"
        elif decision.provenance == "exploratory":
            rec.extraction_status = "ok"
            rec.coverage_stage = "elaborated"
        else:
            rec.extraction_status = "ok"
            rec.coverage_stage = "typed-extracted"
        self._store(rec)
        self.conn.commit()
        return decision


class LeanInventory(Inventory):
    """Dedicated source-only inventory. Keep separate databases per root."""

    @staticmethod
    def _walk(root):
        for path in Inventory._walk(root):
            if path.endswith(".lean"):
                yield path


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="aleph_ir.infrastructure.inventory")
    ap.add_argument("root"); ap.add_argument("--db", required=True)
    ap.add_argument("--batch", type=int, default=None)
    ap.add_argument("--revision", default=""); ap.add_argument("--package", default="")
    ap.add_argument("--module-root", default="",
                    help="Lean module root containing the scan root. "
                         "Default: the scan root. package is not a prefix.")
    ap.add_argument("--pinned-toolchain", default="")
    ap.add_argument("--checked-toolchain", default="")
    ap.add_argument("--lean-only", action="store_true", help="Use a dedicated DB per Lean source root")
    a = ap.parse_args(argv)
    inv = (LeanInventory if a.lean_only else Inventory)(a.db)
    stats = inv.scan(a.root, repo_revision=a.revision, package=a.package,
                     pinned_toolchain=a.pinned_toolchain,
                     checked_toolchain=a.checked_toolchain,
                     module_root=a.module_root, batch=a.batch)
    print(json.dumps({"stats": stats, "counts": inv.counts(),
                      "resolution": inv.resolution_counts()}, sort_keys=True))
    inv.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
