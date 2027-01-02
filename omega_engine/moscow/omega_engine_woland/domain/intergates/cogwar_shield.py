"""cogwar_shield.py
================

The four-part claim hygiene summary headers that intergate candidate summaries
carry. The terminal intergate predicates are evaluated by
``omega_woland::intergates``; this module holds data only.

Governing Epic: EPIC-OE-WOLAND-002
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Tuple

# Mandatory four-part summary section headers
FOUR_PART_SUMMARY_HEADERS: Tuple[str, ...] = (
    "what it supports",
    "what it does not support",
    "narrowest defensible claim",
    "next test needed",
)
