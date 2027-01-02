"""The `_types` schemas govern their embedded dictionary data.

`_types/` holds self-contained schema and data files:
    - abbreviations.yaml (schema with embedded item_schema + 122 records)
    - lexicon.yaml       (schema with embedded item_schema + 59 terms)

These tests read each schema and validate its data against its embedded item_schema,
ensuring required fields, patterns, invariants, and unique constraints are enforced.

AuthorityEffect: None.
"""

from __future__ import annotations

import pathlib
import re

import pytest
import yaml

_TYPES = pathlib.Path(__file__).resolve().parents[2] / "anomalon_councils" / "documentation"


def _load(name: str) -> dict:
    return yaml.safe_load((_TYPES / name).read_text(encoding="utf-8")) or {}


def _item_properties(doc: dict) -> dict:
    if "item_schema" in doc and "properties" in doc["item_schema"]:
        return doc["item_schema"]["properties"]
    return doc.get("properties") or {}


def _required(doc: dict) -> set[str]:
    return {
        name
        for name, spec in _item_properties(doc).items()
        if spec.get("required")
    }


def _optional(doc: dict) -> set[str]:
    return set(_item_properties(doc)) - _required(doc)


# --------------------------------------------------------------------------
# the combined schema and data files exist and declare IType
# --------------------------------------------------------------------------


@pytest.mark.parametrize(
    "file_name,key_name",
    [("lexicon.yaml", "lexicon"), ("abbreviations.yaml", "abbreviations")],
)
def test_each_file_is_a_self_contained_schema_and_data(file_name: str, key_name: str) -> None:
    doc = _load(file_name)
    assert doc.get("implements") == "IType", f"{file_name} must implement IType"
    assert "item_schema" in doc, f"{file_name} must declare item_schema"
    assert key_name in doc, f"{file_name} must declare {key_name} list"
    assert isinstance(doc[key_name], list) and len(doc[key_name]) > 0


# --------------------------------------------------------------------------
# lexicon
# --------------------------------------------------------------------------


def _terms() -> list[dict]:
    return _load("lexicon.yaml")["lexicon"]


def test_the_lexicon_is_substantial() -> None:
    """Guards the degenerate pass: an empty list satisfies every check below."""
    assert len(_terms()) >= 45


def test_every_term_carries_the_required_fields() -> None:
    doc = _load("lexicon.yaml")
    required = _required(doc)
    assert required == {"term", "category", "definition"}

    offenders = [
        f"{entry.get('term', '<unnamed>')}: missing {sorted(required - set(entry))}"
        for entry in _terms()
        if not required <= set(entry)
    ]
    assert not offenders, "\n".join(offenders)


def test_no_term_invents_a_field_the_schema_does_not_declare() -> None:
    doc = _load("lexicon.yaml")
    declared = _required(doc) | _optional(doc)
    offenders = [
        f"{entry['term']}: undeclared {sorted(set(entry) - declared)}"
        for entry in _terms()
        if not set(entry) <= declared
    ]
    assert not offenders, "\n".join(offenders)


def test_term_names_are_unique() -> None:
    names = [entry["term"] for entry in _terms()]
    duplicates = sorted({name for name in names if names.count(name) > 1})
    assert not duplicates, f"duplicate terms: {duplicates}"


def test_definitions_are_substantive() -> None:
    """The schema forbids ungrounded hype; a stub definition is the same failure."""
    offenders = [
        entry["term"] for entry in _terms() if len(entry["definition"].strip()) < 40
    ]
    assert not offenders, f"stub definitions: {offenders}"


def test_cross_references_resolve() -> None:
    """A related_terms pointing nowhere is a broken index, not a hint."""
    names = {entry["term"] for entry in _terms()}
    aliases = {
        alias for entry in _terms() for alias in (entry.get("aliases") or [])
    }
    known = names | aliases

    offenders = []
    for entry in _terms():
        for reference in entry.get("related_terms") or []:
            if reference not in known:
                offenders.append(f"{entry['term']} -> {reference!r}")
    assert not offenders, "unresolved cross-references:\n" + "\n".join(offenders)


def test_the_three_dishonesty_terms_are_distinguished() -> None:
    """They are separate failures with separate detectors, and must stay so.

    A mistake fails its own check. A lie declares one observer and uses another.
    Bullshit declares no observer at all and so is caught at intake rather than
    by replay. Collapsing any two of these loses a detector.
    """
    by_name = {entry["term"]: entry for entry in _terms()}
    for name in ("Mistake", "Lie", "Bullshit"):
        assert name in by_name, f"{name} must be defined"

    assert "replay" in by_name["Mistake"]["definition"].lower()
    assert "observer" in by_name["Lie"]["definition"].lower()
    assert "intake" in by_name["Bullshit"]["definition"].lower()


def test_error_is_not_defined_as_a_single_type() -> None:
    """Residual, defect and refusal are three things.

    A single `Error` term would invite exactly the conflation the split exists
    to prevent.
    """
    names = {entry["term"] for entry in _terms()}
    assert "Error" not in names
    assert {"Residual", "Defect", "Refusal"} <= names


# --------------------------------------------------------------------------
# abbreviations
# --------------------------------------------------------------------------


def _abbreviations() -> list[dict]:
    return _load("abbreviations.yaml")["abbreviations"]


def test_the_abbreviation_list_is_substantial() -> None:
    assert len(_abbreviations()) >= 100


def test_every_abbreviation_carries_the_required_fields() -> None:
    doc = _load("abbreviations.yaml")
    required = _required(doc)
    offenders = [
        f"{entry.get('acronym', '<unnamed>')}: missing {sorted(required - set(entry))}"
        for entry in _abbreviations()
        if not required <= set(entry)
    ]
    assert not offenders, "\n".join(offenders)


def test_acronyms_match_the_declared_pattern() -> None:
    doc = _load("abbreviations.yaml")
    pattern = re.compile(_item_properties(doc)["acronym"]["pattern"])
    offenders = [
        entry["acronym"]
        for entry in _abbreviations()
        if not pattern.fullmatch(entry["acronym"])
    ]
    assert not offenders, f"acronyms violating the declared pattern: {offenders}"


def test_acronyms_are_unique() -> None:
    names = [entry["acronym"] for entry in _abbreviations()]
    duplicates = sorted({name for name in names if names.count(name) > 1})
    assert not duplicates, f"duplicate acronyms: {duplicates}"


def test_a_deprecated_abbreviation_says_what_replaced_it() -> None:
    """The schema's own invariant: retired terminology must not propagate silently.

    An entry may instead explain the retirement in its description; what it may
    not do is go dark.
    """
    offenders = [
        entry["acronym"]
        for entry in _abbreviations()
        if entry.get("is_deprecated")
        and not entry.get("superseded_by")
        and not (entry.get("description") or "").strip()
    ]
    assert not offenders, (
        f"deprecated abbreviations with no replacement and no explanation: {offenders}"
    )
