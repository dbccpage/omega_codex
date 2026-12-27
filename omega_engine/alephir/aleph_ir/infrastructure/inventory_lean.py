"""Lean-source inventory facade (infrastructure). Layer: infrastructure. Owns LeanInventory and the inventory CLI main. A thin facade over inventory_store for Lean source trees.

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


from .inventory_store import Inventory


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
