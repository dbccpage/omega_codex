"""Inventory root identity (infrastructure). Layer: infrastructure. Owns module_root_pair/root_id_of and the source-record row codec shared by the inventory store. Identity helpers only; no storage.

AuthorityEffect: None.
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


_RECORD_FIELDS = {f.name for f in fields(SourceRecord)}
