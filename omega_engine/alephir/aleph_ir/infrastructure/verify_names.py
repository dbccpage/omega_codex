"""Lean declaration-name validation for the verifier (infrastructure). Layer: infrastructure. Owns validate_name and universe-name extraction. Pure string checks; runs no checker.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field, replace
from pathlib import Path

from ..domain import schemas as _schemas


from .verify_common import _FORBIDDEN_TOKENS, _FRAGMENT_COMMAND_TOKENS, _KEYWORDS, _NAME_RE, _UNIVERSE_NAMES


def validate_name(name, what="name"):
    """Reject unsafe declaration/module names (pilot-style, strengthened).

    Each dot-separated component is a plain identifier or a ``«quoted»``
    component (as in ``Aleph.«0.2.1.3.0.FiniteReportWidth»``); keywords,
    whitespace, and punctuation that could break out of the generated
    theorem line are refused.
    """
    if not isinstance(name, str) or not _NAME_RE.fullmatch(name):
        raise ValueError(f"unsafe {what}: {name!r}")
    for comp in name.split("."):
        if comp in _KEYWORDS:
            raise ValueError(f"unsafe {what} (keyword component): {name!r}")
    return name


def _validate_code_fragment(text, what):
    """A statement/proof fragment: single line, no commands, no admissions."""
    if not isinstance(text, str) or not text.strip():
        raise ValueError(f"empty {what}")
    if "\n" in text or "\r" in text:
        raise ValueError(f"{what} must be a single line: {text!r}")
    if "#" in text or ";" in text:
        raise ValueError(f"{what} contains a command separator: {text!r}")
    if _FORBIDDEN_TOKENS.search(text):
        raise ValueError(f"{what} contains a forbidden token: {text!r}")
    if _FRAGMENT_COMMAND_TOKENS.search(text):
        raise ValueError(
            f"{what} contains command-level or metaprogramming syntax: "
            f"{text!r}")
    return text.strip()


def universe_names(count):
    if not isinstance(count, int) or isinstance(count, bool) or not 0 <= count <= 8:
        raise ValueError(f"universe_count out of supported range 0..8: {count!r}")
    names = list(_UNIVERSE_NAMES[:count])
    names += [f"u{i}" for i in range(3, count)]
    return names


def explicit_ref(name, count):
    """``@Name`` or ``@Name.{u, v, w}`` -- explicit universe parameters."""
    validate_name(name)
    if count == 0:
        return "@" + name
    return "@" + name + ".{" + ", ".join(universe_names(count)) + "}"
