"""Evaluation records (domain). Layer: domain, pure. Owns Decl/Edge value objects, evidence levels and text parsing (ir_from_text, edges_from_text). Recorded evidence is reported at its recorded level, never promoted. Does NOT read files or run Lean.

AuthorityEffect: None.
"""
from __future__ import annotations

import difflib
import json
import random
import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from ..domain import schemas as _schemas



POSITIVE = set(_schemas.POSITIVE_EVIDENCE)


DEFAULT_TOOLCHAIN = "4.35.0"  # toolchain-upgraded label; pilot evidence is 4.33.0


@dataclass(frozen=True)
class Decl:
    file: str  # source_file identity (ExportIR) / pilot file
    name: str
    kind: str
    universes: int  # len(level_params)
    type_tree: object
    body_tree: object
    corpus: str
    module: str = ""
    level_params: tuple = ()
    schema_version: int = _schemas.DECLARATION_SCHEMA_VERSION

    @property
    def last(self) -> str:
        return self.name.rsplit(".", 1)[-1]

    @property
    def identity(self) -> tuple:
        """Exact declaration identity: same display name in a
        different corpus/module/file is a different declaration."""
        return (self.corpus, self.module, self.file, self.name)


@dataclass(frozen=True)
class Edge:
    left: str
    right: str
    evidence: str  # coarse class: RFL / IFF / SEPARATED / UNRESOLVED
    toolchain: str | None = None  # normalized bare version, if known
    fine_class: str | None = None  # verifier class/relation, verbatim
    owner: str | None = None
    # Proposition-bearing evidence identity (schemas v2); absent = the
    # record is incomplete and cannot promote as current evidence.
    proposition: object = None
    contract: object = None
    proof_artifact: object = None
    environment: str | None = None  # environment identity, if recorded
    environment_kind: str | None = None  # partial fingerprint vs full manifest
    env_manifest: object = None
    replayed: bool = False  # replayed in the current run (caller-asserted)

    @property
    def evidence_complete(self) -> bool:
        return _schemas.evidence_completeness(
            proposition=self.proposition, contract=self.contract,
            proof_artifact=self.proof_artifact,
            environment=self.environment,
            env_manifest=self.env_manifest)[0]


def corpus_of(file: str, name: str = "", module: str = "") -> str:
    """Corpus classification; see ``schemas.corpus_of`` (single owner)."""
    return _schemas.corpus_of(file, module, name)


def decl_from_row(row) -> Decl:
    """Canonical ``Decl`` from any producer row (see ``schemas``)."""
    r = _schemas.normalize_declaration_row(row)
    return Decl(r["source_file"], r["name"], r["kind"], r["universe_count"],
                r["type_tree"], r["body_tree"], r["corpus"],
                module=r["module"], level_params=tuple(r["level_params"]),
                schema_version=r["schema_version"])


def ir_from_text(text: str, *, suffix: str = "") -> list[Decl]:
    """Parse IR JSONL text in any producer format (pure).

    File reading is owned by ``infrastructure.corpus_files.load_ir`` (RPO).
    """
    return [decl_from_row(r)
            for r in _schemas.declaration_rows_from_text(text, suffix=suffix)]


def edge_from_row(row: dict, *, toolchain: str | None = None) -> Edge:
    """Canonical ``Edge`` from any producer row (see ``schemas``)."""
    r = _schemas.normalize_evidence_row(row, toolchain=toolchain)
    return Edge(r["left"], r["right"], r["evidence"], r["toolchain"],
                fine_class=r["class"], owner=r["owner"],
                proposition=r["proposition"], contract=r["contract"],
                proof_artifact=r["proof_artifact"],
                environment=r["environment"],
                environment_kind=r["environment_kind"],
                env_manifest=r["env_manifest"],
                replayed=bool(row.get("replayed")))


EVIDENCE_LEVELS = ("historical", "toolchain-compatible",
                   "environment-compatible", "current-replay")


_LEVEL_RANK = {name: i for i, name in enumerate(EVIDENCE_LEVELS)}


def evidence_status(edge: Edge, expected_toolchain=DEFAULT_TOOLCHAIN, *,
                    expected_environment=None,
                    expected_environment_kind=None) -> str:
    """Level of one recorded edge against the expected toolchain/env.

    ``historical`` < ``toolchain-compatible`` <
    ``environment-compatible`` < ``current-replay``.  Environment
    compatibility requires the expected environment to be supplied, the
    recorded identity to equal it, and *both* kinds to be a full
    environment manifest: a partial fingerprint (or unknown kind) caps
    at toolchain-compatible even when the values match, because the
    unhashed remainder of the environment may have changed.  Current
    replay additionally requires ``edge.replayed``; a recorded row alone
    is never current evidence.
    """
    if not _schemas.toolchain_matches(edge.toolchain, expected_toolchain):
        return "historical"
    full = _schemas.FULL_ENVIRONMENT_KIND
    env_ok = (expected_environment is not None
              and edge.environment is not None
              and edge.environment == expected_environment
              and edge.environment_kind == full
              and expected_environment_kind == full)
    if not env_ok:
        return "toolchain-compatible"
    return "current-replay" if edge.replayed else "environment-compatible"


def edges_from_text(text: str, *, suffix: str = "",
                    toolchain: str | None = None,
                    evidence_key: str = "evidence") -> list[Edge]:
    """Parse evidence text in any producer format (pure): pilot TSV,
    generic TSV/JSONL, or the verifier's JSON array of checked-edge rows.
    ``toolchain`` stamps rows that carry none of their own. File reading
    is owned by ``infrastructure.corpus_files.load_edges`` (RPO)."""
    rows = _schemas.parse_rows_text(text, suffix=suffix)
    edges = []
    for r in rows:
        if evidence_key != "evidence" and isinstance(r, dict) \
                and r.get(evidence_key) is not None:
            r = {**r, "evidence": r[evidence_key]}
        edges.append(edge_from_row(r, toolchain=toolchain))
    return edges
