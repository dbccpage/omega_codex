from __future__ import annotations

"""
Colour and ColourSignature Domain Value Objects.
================================================

Canonical finite colours for the Anomalon operadic categories:
State, Proof, Paper, Code, Contract, Receipt, Ledger, Diagram, Audit, Post.

This tuple is the single admitted colour vocabulary and must stay identical to
``ADMITTED_COLOURS`` in ``infrastructure/legacy/models.py`` and to the ``colours``
block of ``.agents/operad/operad_signature.json``. It previously omitted
``Contract`` and ``Diagram``, which silently changed the arity of every skill
declaring them and rewrote their target colour to ``Receipt`` -- 16 admitted
skills were affected, among them ``blackrod``, ``rip-lawyers`` and
``nomos-law-contract-manager``.

AuthorityEffect: None.
"""
from dataclasses import dataclass
from typing import Sequence
from .colours_support import ADMITTED_FINITE_COLOURS
from .colour import Colour
from .colour_signature import ColourSignature
