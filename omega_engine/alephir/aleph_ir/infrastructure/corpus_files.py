"""Producer-file repository: the one owner of corpus file reading (RPO).

Layer: infrastructure. Owns reading declaration/evidence/record/whitelist
files from disk and delegating parsing to pure domain functions
(`domain.schemas`, `domain.evaluate_records`, `domain.detect_records`,
`domain.detect_alias_subterms`). Domain and use-case code never open
files; they call the pure text parsers or receive loaded values.
Does NOT interpret, verify, or promote anything it loads.

AuthorityEffect: None.
"""
from __future__ import annotations

from pathlib import Path

from ..domain import schemas as _schemas
from ..domain.detect_alias_subterms import AliasWhitelist, alias_whitelist_from_text
from ..domain.detect_records import Record, load_records
from ..domain.evaluate_records import Decl, Edge, edges_from_text, ir_from_text


def read_text(path: str | Path) -> str:
    return Path(path).read_text()


def load_declaration_rows(path: str | Path) -> list[dict]:
    p = Path(path)
    return _schemas.declaration_rows_from_text(p.read_text(), suffix=p.suffix)


def load_evidence_rows(path: str | Path, *, toolchain=None) -> list[dict]:
    p = Path(path)
    return _schemas.evidence_rows_from_text(
        p.read_text(), suffix=p.suffix, toolchain=toolchain)


def load_ir(path: str | Path) -> list[Decl]:
    p = Path(path)
    return ir_from_text(p.read_text(), suffix=p.suffix)


def load_edges(path: str | Path, *, toolchain: str | None = None,
               evidence_key: str = "evidence") -> list[Edge]:
    p = Path(path)
    return edges_from_text(p.read_text(), suffix=p.suffix,
                           toolchain=toolchain, evidence_key=evidence_key)


def load_records_from_file(path: str | Path) -> list[Record]:
    return load_records(Path(path).read_text().splitlines())


def load_alias_whitelist(path: str | Path) -> AliasWhitelist:
    return alias_whitelist_from_text(Path(path).read_text())
