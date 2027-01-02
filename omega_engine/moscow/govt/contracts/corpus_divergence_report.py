"""Measure contract-corpus divergence using the user-selected governance root.

The chosen root is ``contract_governance`` (Jeremy, 2026-11-20). The
identity-keyed ratchet records this narrower comparison; it is not comparable
to the former estate-wide baseline. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from pathlib import Path


ROOT_DIR = Path(__file__).resolve().parents[2]
CRATE_CORPUS = (
    ROOT_DIR
    / "omega_engine_governance/contracts/contract_canonical_definitions"
)
CANON_CORPUS = ROOT_DIR / "omega_engine_governance/contracts/contract_governance"
BASELINE_PATH = Path(__file__).with_name("corpus_divergence_baseline.json")

BASELINE_SCHEMA = "omega.contract.corpus_divergence_baseline.v1"


class CorpusReportError(RuntimeError):
    """A corpus could not be read as the report requires."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


@dataclass(frozen=True)
class Divergence:
    """How the crate-local corpus stands against the canonical one."""

    crate_files: int
    canon_files: int
    shared: tuple[str, ...] = field(default=())
    identical: tuple[str, ...] = field(default=())
    drifted: tuple[str, ...] = field(default=())
    ambiguous: tuple[str, ...] = field(default=())
    crate_only: int = 0
    canon_only: int = 0

    def as_baseline(self) -> dict:
        return {
            "schema": BASELINE_SCHEMA,
            "note": (
                "Ratchet baseline for the contract_governance root selected on 2026-11-20. "
                "This is narrower than the prior estate-wide baseline. Drift may "
                "shrink but not grow; identities, not only counts, are recorded."
            ),
            "crate_files": self.crate_files,
            "canon_files": self.canon_files,
            "crate_only": self.crate_only,
            "canon_only": self.canon_only,
            "identical": list(self.identical),
            "drifted": list(self.drifted),
            "ambiguous": list(self.ambiguous),
        }


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _index(root: Path, pattern: str) -> dict[str, list[Path]]:
    if not root.is_dir():
        raise CorpusReportError("CORPUS_MISSING", f"corpus directory is missing: {root}")
    found: dict[str, list[Path]] = {}
    for path in sorted(root.rglob(pattern)):
        if path.is_file():
            found.setdefault(path.name, []).append(path)
    return found


def measure(
    crate_corpus: Path | None = None, canon_corpus: Path | None = None
) -> Divergence:
    crate_root = Path(crate_corpus) if crate_corpus is not None else CRATE_CORPUS
    canon_root = Path(canon_corpus) if canon_corpus is not None else CANON_CORPUS

    crate = _index(crate_root, "*.yaml")
    canon = _index(canon_root, "*.contract.yaml")

    shared = sorted(set(crate) & set(canon))
    identical: list[str] = []
    drifted: list[str] = []
    ambiguous: list[str] = []

    for name in shared:
        # A basename occurring more than once on either side cannot be compared
        # pairwise without a path convention neither corpus declares. Recorded
        # as ambiguous rather than guessed, because guessing here would report
        # drift that may not exist -- or hide drift that does.
        if len(crate[name]) != 1 or len(canon[name]) != 1:
            ambiguous.append(name)
            continue
        if _sha256(crate[name][0]) == _sha256(canon[name][0]):
            identical.append(name)
        else:
            drifted.append(name)

    return Divergence(
        crate_files=sum(len(v) for v in crate.values()),
        canon_files=sum(len(v) for v in canon.values()),
        shared=tuple(shared),
        identical=tuple(identical),
        drifted=tuple(drifted),
        ambiguous=tuple(ambiguous),
        crate_only=len(set(crate) - set(canon)),
        canon_only=len(set(canon) - set(crate)),
    )


def load_baseline(path: Path | None = None) -> dict:
    target = Path(path) if path is not None else BASELINE_PATH
    if not target.is_file():
        raise CorpusReportError(
            "BASELINE_MISSING", f"divergence baseline is missing: {target}"
        )
    try:
        data = json.loads(target.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise CorpusReportError(
            "BASELINE_MALFORMED", f"{target.name} is not valid JSON: {exc.msg}"
        ) from exc
    if data.get("schema") != BASELINE_SCHEMA:
        raise CorpusReportError(
            "BASELINE_SCHEMA",
            f"expected {BASELINE_SCHEMA}, found {data.get('schema')!r}",
        )
    return data


def write_baseline(divergence: Divergence, path: Path | None = None) -> Path:
    """Write the ratchet baseline. Human-gated; never called by a test."""
    target = Path(path) if path is not None else BASELINE_PATH
    # newline is forced: on Windows write_text translates "\n" to CRLF, and this
    # repository is LF-only. A baseline write must not dirty the file it records.
    target.write_text(
        json.dumps(divergence.as_baseline(), indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return target


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--write-baseline",
        action="store_true",
        help="rewrite the ratchet baseline; a human decision, not a test action",
    )
    args = parser.parse_args(argv)

    divergence = measure()
    print("contract corpus divergence")
    print(f"  crate-local files     : {divergence.crate_files}")
    print(f"  canonical files       : {divergence.canon_files}")
    print(f"  shared basenames      : {len(divergence.shared)}")
    print(f"  byte-identical        : {len(divergence.identical)}")
    print(f"  DRIFTED               : {len(divergence.drifted)}")
    print(f"  ambiguous (dup names) : {len(divergence.ambiguous)}")
    print(f"  crate-only basenames  : {divergence.crate_only}")
    print(f"  canon-only basenames  : {divergence.canon_only}")

    if args.write_baseline:
        written = write_baseline(divergence)
        print()
        print(f"baseline written: {written}")
        print("AuthorityEffect: None. Recording divergence is not resolving it.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
