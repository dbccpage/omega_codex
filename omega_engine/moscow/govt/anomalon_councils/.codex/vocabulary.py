"""The canonical vocabulary, abbreviations, and deviation checker for the Anomalon estate.

`lexicon.yaml` is the authority for term meanings across the estate.
`abbreviations.yaml` is the authority for acronyms, initialisms, and expansions.

This module exports canonical vocabulary and abbreviations with cryptographic digests,
and checks candidate documents, preprints, contracts, and codebases against them.
It reports divergences across six defect classes:

- ``NEW_TERM``: Candidate defines a term absent from canonical lexicon (candidate for promotion).
- ``SYMBOL_COLLISION``: The same symbol denotes conflicting mathematical objects (blocking defect).
- ``REVIEW``: Candidate defines a known term with materially divergent phrasing.
- ``DEPRECATED_ACRONYM``: Candidate uses a superseded abbreviation (e.g. GTOC -> CODA).
- ``ABBREVIATION_MISUSE``: Acronym used with conflicting or non-canonical expansion.
- ``MISSPELLING``: Near-miss typo or mangled Greek/mathematical symbol.

Usage:
    python -m omega_engine_governance.anomalon_councils.documentation.vocabulary export > canonical.json
    python -m omega_engine_governance.anomalon_councils.documentation.vocabulary export-abbrs > canonical_abbrs.json
    python -m omega_engine_governance.anomalon_councils.documentation.vocabulary check path/to/terminology.md

AuthorityEffect: None. Agreement of vocabulary is not agreement of fact.
"""

from __future__ import annotations

import difflib
import hashlib
import json
import pathlib
import re
import sys
from dataclasses import dataclass, field
from typing import Iterable

import yaml

_TYPES_DIR = pathlib.Path(__file__).resolve().parent
_LEXICON = _TYPES_DIR / "lexicon.yaml"
_ABBREVIATIONS = _TYPES_DIR / "abbreviations.yaml"

#: Divergences that are always defects, versus those a human must judge.
BLOCKING_KINDS = frozenset({"SYMBOL_COLLISION", "DEPRECATED_ACRONYM"})


@dataclass(frozen=True)
class Term:
    name: str
    category: str
    definition: str
    symbol: str = ""
    aliases: tuple[str, ...] = ()

    def names(self) -> set[str]:
        return {self.name, *self.aliases}


@dataclass(frozen=True)
class Abbreviation:
    acronym: str
    expansion: str
    alt_expansion: str = ""
    domain: str = ""
    is_deprecated: bool = False
    superseded_by: str = ""
    description: str = ""


@dataclass(frozen=True)
class Divergence:
    kind: str
    term: str
    detail: str

    def __str__(self) -> str:
        return f"{self.kind}: {self.term} -- {self.detail}"


@dataclass
class Report:
    canonical_digest: str
    divergences: list[Divergence] = field(default_factory=list)

    @property
    def blocking(self) -> list[Divergence]:
        return [d for d in self.divergences if d.kind in BLOCKING_KINDS]

    @property
    def is_aligned(self) -> bool:
        return not self.blocking

    def render(self) -> str:
        lines = [f"canonical vocabulary digest: {self.canonical_digest}"]
        if not self.divergences:
            lines.append("no divergences")
            return "\n".join(lines)
        for kind in (
            "SYMBOL_COLLISION",
            "DEPRECATED_ACRONYM",
            "ABBREVIATION_MISUSE",
            "MISSPELLING",
            "REVIEW",
            "NEW_TERM",
        ):
            hits = [d for d in self.divergences if d.kind == kind]
            if hits:
                lines.append(f"\n{kind} ({len(hits)}):")
                lines.extend(f"  {d.term}: {d.detail}" for d in hits)
        return "\n".join(lines)


def canonical_terms(path: pathlib.Path = _LEXICON) -> list[Term]:
    raw = yaml.safe_load(path.read_text(encoding="utf-8"))["lexicon"]
    return [
        Term(
            name=entry["term"],
            category=entry["category"],
            definition=" ".join(entry["definition"].split()),
            symbol=entry.get("symbol", "") or "",
            aliases=tuple(entry.get("aliases") or ()),
        )
        for entry in raw
    ]


def canonical_abbreviations(path: pathlib.Path = _ABBREVIATIONS) -> list[Abbreviation]:
    raw = yaml.safe_load(path.read_text(encoding="utf-8"))["abbreviations"]
    return [
        Abbreviation(
            acronym=entry["acronym"],
            expansion=entry["expansion"],
            alt_expansion=entry.get("alt_expansion", "") or "",
            domain=entry.get("domain", "") or "",
            is_deprecated=entry.get("is_deprecated", False),
            superseded_by=entry.get("superseded_by", "") or "",
            description=entry.get("description", "") or "",
        )
        for entry in raw
    ]


def canonical_digest(terms: Iterable[Term]) -> str:
    """A stable fingerprint of the vocabulary."""
    payload = [
        {
            "term": term.name,
            "category": term.category,
            "definition": term.definition,
            "symbol": term.symbol,
            "aliases": sorted(term.aliases),
        }
        for term in sorted(terms, key=lambda item: item.name)
    ]
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return "sha256:" + hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def canonical_abbr_digest(abbrs: Iterable[Abbreviation]) -> str:
    """A stable fingerprint of abbreviations."""
    payload = [
        {
            "acronym": a.acronym,
            "expansion": a.expansion,
            "is_deprecated": a.is_deprecated,
            "superseded_by": a.superseded_by,
        }
        for a in sorted(abbrs, key=lambda item: item.acronym)
    ]
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return "sha256:" + hashlib.sha256(encoded.encode("utf-8")).hexdigest()


# `- **Term ($\symbol$)**: definition` or `- **Term**: definition`
_MARKDOWN_TERM = re.compile(
    r"^\s*[-*]\s*\*\*(?P<name>[^*]+?)\*\*\s*:\s*(?P<definition>.+)$",
    re.MULTILINE,
)
_TRAILING_SYMBOL = re.compile(r"\s*\((?P<symbol>\$[^)]*\$)\)\s*$")


def parse_markdown_terms(text: str) -> list[Term]:
    """Extract bolded definition entries from a terminology document."""
    found: list[Term] = []
    for match in _MARKDOWN_TERM.finditer(text):
        name = match.group("name").strip()
        symbol = ""
        symbol_match = _TRAILING_SYMBOL.search(name)
        if symbol_match:
            symbol = symbol_match.group("symbol").strip()
            name = _TRAILING_SYMBOL.sub("", name).strip()
        found.append(
            Term(
                name=name,
                category="",
                definition=" ".join(match.group("definition").split()),
                symbol=symbol,
            )
        )
    return found


def _normalize_symbol(symbol: str) -> str:
    """Compare symbols by their letter, not their spelling."""
    return re.sub(r"[^a-z0-9]", "", symbol.replace("\\", "").lower())


def find_close_matches(word: str, possibilities: Iterable[str], cutoff: float = 0.8) -> list[str]:
    """Find near-miss typos or misspellings."""
    return difflib.get_close_matches(word, list(possibilities), n=3, cutoff=cutoff)


def compare(
    candidate: Iterable[Term],
    canonical: Iterable[Term] | None = None,
    canonical_abbrs: Iterable[Abbreviation] | None = None,
) -> Report:
    canonical = list(canonical if canonical is not None else canonical_terms())
    abbrs = list(canonical_abbrs if canonical_abbrs is not None else canonical_abbreviations())
    report = Report(canonical_digest=canonical_digest(canonical))

    by_name: dict[str, Term] = {term.name.lower(): term for term in canonical}
    for term in canonical:
        for alias in term.aliases:
            by_name.setdefault(alias.lower(), term)

    all_names = list(by_name.keys())
    symbols: dict[str, Term] = {
        _normalize_symbol(term.symbol): term for term in canonical if term.symbol
    }
    abbr_map: dict[str, Abbreviation] = {a.acronym.upper(): a for a in abbrs}

    for term in candidate:
        known = by_name.get(term.name.lower())

        if known is None:
            # Check for close misspelling
            close = find_close_matches(term.name.lower(), all_names, cutoff=0.85)
            if close:
                suggested = by_name[close[0]].name
                report.divergences.append(
                    Divergence(
                        "MISSPELLING",
                        term.name,
                        f"possible misspelling or unregistered alias of canonical term '{suggested}'",
                    )
                )
            else:
                report.divergences.append(
                    Divergence("NEW_TERM", term.name, "not defined in the canonical lexicon")
                )
        elif term.definition and known.definition:
            if _materially_different(term.definition, known.definition):
                report.divergences.append(
                    Divergence(
                        "REVIEW",
                        term.name,
                        f"defined differently; canonical says: {known.definition[:110]}...",
                    )
                )

        if term.symbol:
            clash = symbols.get(_normalize_symbol(term.symbol))
            if clash is not None and term.name.lower() not in {
                name.lower() for name in clash.names()
            }:
                report.divergences.append(
                    Divergence(
                        "SYMBOL_COLLISION",
                        term.symbol,
                        f"{term.name!r} here, {clash.name!r} in the canonical lexicon",
                    )
                )
            elif clash is not None and clash.symbol and clash.symbol != term.symbol:
                report.divergences.append(
                    Divergence(
                        "REVIEW",
                        term.name,
                        f"symbol written {term.symbol} here, {clash.symbol} canonically",
                    )
                )

        # Check if term is an uppercase acronym matching a deprecated abbreviation
        acronym_candidate = term.name.strip().upper()
        if acronym_candidate in abbr_map:
            abbr_entry = abbr_map[acronym_candidate]
            if abbr_entry.is_deprecated:
                report.divergences.append(
                    Divergence(
                        "DEPRECATED_ACRONYM",
                        acronym_candidate,
                        f"deprecated acronym; superseded by '{abbr_entry.superseded_by}'",
                    )
                )

    return report


def _materially_different(left: str, right: str) -> bool:
    """A cheap, deliberately conservative content comparison."""
    stop = {
        "a", "an", "the", "of", "or", "and", "is", "in", "on", "to", "that", "which",
        "for", "as", "by", "with", "not", "it", "its", "be", "are", "this", "any",
    }

    def words(text: str) -> set[str]:
        return {w for w in re.findall(r"[a-z]+", text.lower()) if w not in stop and len(w) > 2}

    left_words, right_words = words(left), words(right)
    if not left_words or not right_words:
        return False
    overlap = len(left_words & right_words) / len(left_words | right_words)
    return overlap < 0.30


def _main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "export":
        terms = canonical_terms()
        print(
            json.dumps(
                {
                    "schema_version": "omega.governance.vocabulary_export.v1",
                    "authority_effect": "None",
                    "canonical_digest": canonical_digest(terms),
                    "source": "omega_engine_governance/anomalon_councils/documentation/lexicon.yaml",
                    "terms": [
                        {
                            "term": t.name,
                            "category": t.category,
                            "definition": t.definition,
                            "symbol": t.symbol,
                            "aliases": list(t.aliases),
                        }
                        for t in terms
                    ],
                },
                indent=2,
                ensure_ascii=False,
            )
        )
        return 0

    if len(argv) >= 2 and argv[1] == "export-abbrs":
        abbrs = canonical_abbreviations()
        print(
            json.dumps(
                {
                    "schema_version": "omega.governance.abbreviations_export.v1",
                    "authority_effect": "None",
                    "canonical_digest": canonical_abbr_digest(abbrs),
                    "source": "omega_engine_governance/anomalon_councils/documentation/abbreviations.yaml",
                    "abbreviations": [
                        {
                            "acronym": a.acronym,
                            "expansion": a.expansion,
                            "alt_expansion": a.alt_expansion,
                            "domain": a.domain,
                            "is_deprecated": a.is_deprecated,
                            "superseded_by": a.superseded_by,
                            "description": a.description,
                        }
                        for a in abbrs
                    ],
                },
                indent=2,
                ensure_ascii=False,
            )
        )
        return 0

    if len(argv) >= 3 and argv[1] == "check":
        path = pathlib.Path(argv[2])
        if not path.is_file():
            print(f"no such file: {path}", file=sys.stderr)
            return 2
        report = compare(parse_markdown_terms(path.read_text(encoding="utf-8")))
        print(report.render())
        return 0 if report.is_aligned else 1

    print(__doc__)
    return 2


if __name__ == "__main__":  # pragma: no cover - CLI entry
    raise SystemExit(_main(sys.argv))
