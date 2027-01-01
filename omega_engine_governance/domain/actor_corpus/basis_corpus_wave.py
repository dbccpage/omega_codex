"""Pure dual-use shape and coverage policies for council cognitive-basis waves.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any

AUTHORITY_EFFECT = "None"


WAVE_ID = "dev_4e_life_domains_2026_08"


REQUIRED_TOP_KEYS: tuple[str, ...] = ("uid", "label", "properties")


REQUIRED_DOMAINS: frozenset[str] = frozenset(
    {
        "4e",
        "manipulation_tactics",
        "pedagogy",
        "philosophy",
        "religion",
        "death_and_dying",
        "addiction",
    }
)


FOUR_E_CLAIMS: frozenset[str] = frozenset({"embodied", "embedded", "enacted", "extended"})


WAVE_FILES: tuple[str, ...] = (
    "basis_cognitive_science.jsonl",
    "basis_cognitive_exploits.jsonl",
    "basis_cognitive_warfare.jsonl",
    "basis_philosophy.jsonl",
    "basis_pedagogy.jsonl",
    "basis_religion.jsonl",
    "basis_death_and_dying.jsonl",
    "basis_addiction.jsonl",
)


CONFIRMATION_BIAS_UID = "cognitive_exploits:biases:1"


class WaveRecordError(ValueError):
    """A JSONL line in the wave failed the dual-use shape."""


def _countermeasure_text(properties: Mapping[str, Any]) -> str:
    for key in ("countermeasure", "cognitive_warfare_defense"):
        value = properties.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
        if isinstance(value, Sequence) and not isinstance(value, (str, bytes)):
            texts = [str(item).strip() for item in value if str(item).strip()]
            if texts:
                return texts[0]
    return ""


def validate_wave_record(obj: Mapping[str, Any], *, source: str = "") -> None:
    """Raise if a wave record is missing dual-use shape."""
    prefix = f"{source}: " if source else ""
    for key in REQUIRED_TOP_KEYS:
        if key not in obj:
            raise WaveRecordError(f"{prefix}missing key {key!r}")
    uid = obj["uid"]
    if not isinstance(uid, str) or not uid.strip():
        raise WaveRecordError(f"{prefix}uid must be a non-empty string")
    label = obj["label"]
    if not isinstance(label, str) or not label.strip():
        raise WaveRecordError(f"{prefix}label must be a non-empty string")
    properties = obj["properties"]
    if not isinstance(properties, Mapping):
        raise WaveRecordError(f"{prefix}properties must be an object")
    if properties.get("authority_effect") != AUTHORITY_EFFECT:
        raise WaveRecordError(f"{prefix}authority_effect must be {AUTHORITY_EFFECT!r}")
    domain = properties.get("domain")
    if domain not in REQUIRED_DOMAINS:
        raise WaveRecordError(f"{prefix}domain {domain!r} is not a required domain")
    if not _countermeasure_text(properties):
        raise WaveRecordError(f"{prefix}missing countermeasure")


def is_wave_record(obj: Mapping[str, Any]) -> bool:
    properties = obj.get("properties")
    if not isinstance(properties, Mapping):
        return False
    return properties.get("corpus_wave") == WAVE_ID


def assert_unique_uids(records: Sequence[Mapping[str, Any]]) -> None:
    seen: dict[str, int] = {}
    for obj in records:
        uid = str(obj["uid"])
        seen[uid] = seen.get(uid, 0) + 1
    dupes = sorted(uid for uid, count in seen.items() if count > 1)
    if dupes:
        raise WaveRecordError(f"duplicate wave uids: {dupes}")


def domain_coverage(records: Sequence[Mapping[str, Any]]) -> dict[str, int]:
    counts = {domain: 0 for domain in sorted(REQUIRED_DOMAINS)}
    for obj in records:
        domain = obj["properties"]["domain"]
        counts[domain] = counts.get(domain, 0) + 1
    return counts


def four_e_claim_names(records: Sequence[Mapping[str, Any]]) -> set[str]:
    names: set[str] = set()
    for obj in records:
        props = obj["properties"]
        if props.get("domain") != "4e":
            continue
        name = props.get("name")
        if isinstance(name, str) and name.strip():
            names.add(name.strip())
    return names


def coverage_report(records: Sequence[Mapping[str, Any]]) -> str:
    coverage = domain_coverage(records)
    claims = four_e_claim_names(records)
    lines = [
        f"wave_id={WAVE_ID}",
        f"authority_effect={AUTHORITY_EFFECT}",
        f"wave_records={len(records)}",
        "domain_coverage:",
    ]
    for domain in sorted(coverage):
        lines.append(f"  {domain}: {coverage[domain]}")
    lines.append("four_e_claims: " + ", ".join(sorted(claims)) if claims else "four_e_claims:")
    missing = sorted(domain for domain, count in coverage.items() if count < 1)
    if missing:
        lines.append("missing_domains: " + ", ".join(missing))
    else:
        lines.append("missing_domains: none")
    return "\n".join(lines) + "\n"
