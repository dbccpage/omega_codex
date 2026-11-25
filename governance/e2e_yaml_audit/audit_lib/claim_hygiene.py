"""Claim-hygiene and role-summary validators matching checks_g09 and user rules."""

from __future__ import annotations

import re
from typing import Any
import unicodedata

# Matches checks_g09/tests/test_tripartite_correspondence_audit.rs:15-37
FORBIDDEN_PHRASES: tuple[str, ...] = (
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "ontology",
    "philosophy",
    "philosophical",
)

_PHRASE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
    (
        phrase,
        re.compile(r"(?<!\w)" + re.escape(phrase) + r"(?!\w)", re.IGNORECASE | re.UNICODE),
    )
    for phrase in FORBIDDEN_PHRASES
)


def find_forbidden_phrases(text: str) -> list[str]:
    """Return sorted distinct forbidden whole-word phrases found in `text`."""
    nfkd = unicodedata.normalize("NFKD", text)
    no_marks = "".join(
        ch for ch in nfkd if unicodedata.category(ch) not in ("Mn", "Mc", "Me")
    )
    normalized = re.sub(r"\s+", " ", unicodedata.normalize("NFKC", no_marks))
    hits: list[str] = []
    for phrase, pat in _PHRASE_PATTERNS:
        if pat.search(normalized):
            hits.append(phrase)
    return hits


def validate_role_summary(
    summary: Any,
    *,
    context: str = "role_summary",
    max_len: int = 200,
) -> list[str]:
    """Validate that a role summary is a non-empty <=200-char claim-hygiene clean string."""
    errors: list[str] = []
    if not isinstance(summary, str):
        errors.append(f"{context}: expected str, got {type(summary).__name__}")
        return errors
    if not summary.strip():
        errors.append(f"{context}: empty or whitespace-only summary")
        return errors
    if any(
        unicodedata.category(ch) in ("Cc", "Cf") or ch in ("\u2028", "\u2029")
        for ch in summary
    ):
        errors.append(f"{context}: contains control character(s) or newline")
    if len(summary) > max_len:
        errors.append(f"{context}: length {len(summary)} exceeds {max_len} chars")
    hits = find_forbidden_phrases(summary)
    if hits:
        errors.append(f"{context}: forbidden claim-hygiene phrase(s): {', '.join(hits)}")
    return errors
