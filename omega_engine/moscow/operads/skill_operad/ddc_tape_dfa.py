from __future__ import annotations
import enum
import hashlib
import json
import math
import re
import tempfile
import uuid
from datetime import datetime, timezone
from pathlib import Path
from types import MappingProxyType, TracebackType
from typing import Any
from typing_extensions import Self
from .ddc_trace_logger_support import _default_effect, _get_default_trace_dir, _step_hash


class DDCTapeDFA:
    """Fail-closed validator for versioned DDC letter-calculus dialects.

    Two incompatible refusal laws exist. The dialect is therefore
    evidence carried by the tape, not an implicit global choice.
    ``experimental-z-v1`` adds ``Z·T`` for a refused or unresolved research
    target; ``Z`` never denotes a removed obstruction.
    """

    LEGACY_V1 = "legacy-v1"
    OEARS_V1 = "oears-v1"
    EXPERIMENTAL_Z_V1 = "experimental-z-v1"
    _BASE_ALPHABET = frozenset({"E", "R", "C", "I", "Λ", "D", "M", "T"})
    _EXPERIMENTAL_START = frozenset({"E", "R"})
    _NON_TERMINAL_SUCCESSORS = frozenset({"E", "R", "C", "I", "Λ", "D", "Z", "T"})
    _EXPERIMENTAL_TRANSITIONS = MappingProxyType(
        {
            "E": _NON_TERMINAL_SUCCESSORS,
            "R": _NON_TERMINAL_SUCCESSORS,
            "C": _NON_TERMINAL_SUCCESSORS,
            "Λ": _NON_TERMINAL_SUCCESSORS,
            "D": _NON_TERMINAL_SUCCESSORS,
            "I": frozenset({"T"}),
            "Z": frozenset({"T"}),
            "T": frozenset(),
        }
    )

    @classmethod
    def tokenize(cls, tape: str) -> list[str]:
        from .ddc_tape_validation_error import DDCTapeValidationError

        value = tape.strip()
        if not value:
            raise DDCTapeValidationError("DDC tape cannot be empty.")
        separated = re.sub("[.\\-\\s]+", " ", value).strip()
        if " " in separated:
            tokens: list[str] = []
            for tok in separated.split():
                if tok in ("L", "Lambda"):
                    tokens.append("Λ")
                else:
                    tokens.append(tok)
            return tokens
        tokens: list[str] = []
        cursor = 0
        while cursor < len(separated):
            if separated.startswith("Lambda", cursor):
                tokens.append("Λ")
                cursor += len("Lambda")
            else:
                tok = separated[cursor]
                if tok == "L":
                    tokens.append("Λ")
                else:
                    tokens.append(tok)
                cursor += 1
        return tokens

    @classmethod
    def _validate(cls, tape: str, dialect: str, *, require_complete: bool) -> bool:
        from .ddc_tape_validation_error import DDCTapeValidationError

        dialect_value = getattr(dialect, "value", dialect)
        if dialect_value not in {cls.LEGACY_V1, cls.OEARS_V1, cls.EXPERIMENTAL_Z_V1}:
            raise DDCTapeValidationError(f"Unknown DDC dialect '{dialect_value}'.")
        tokens = cls.tokenize(tape)
        alphabet = set(cls._BASE_ALPHABET)
        if dialect_value == cls.EXPERIMENTAL_Z_V1:
            alphabet.remove("M")
            alphabet.add("Z")
            if tokens[0] not in cls._EXPERIMENTAL_START:
                raise DDCTapeValidationError(
                    f"Experimental DDC tape must start with E or R, got '{tokens[0]}'."
                )
            if require_complete and tokens[-1] != "T":
                if tokens[-1] == "Z":
                    raise DDCTapeValidationError(
                        "Experimental refusal Z must be followed by T, got 'end-of-tape'."
                    )
                raise DDCTapeValidationError("Experimental DDC tape must end with terminal T.")
        for index, token in enumerate(tokens):
            if token not in alphabet:
                raise DDCTapeValidationError(
                    f"Invalid DDC letter '{token}' at index {index} for dialect {dialect_value}."
                )
            if token == "T" and index != len(tokens) - 1:
                raise DDCTapeValidationError(
                    f"T absorption rule violated: letter '{tokens[index + 1]}' after terminal T."
                )
            if token == "M":
                if dialect_value == cls.LEGACY_V1:
                    if index < len(tokens) - 1 and tokens[index + 1] != "T":
                        raise DDCTapeValidationError(
                            f"Refusal letter M must be followed by terminal T, got '{tokens[index + 1]}'."
                        )
                elif index != len(tokens) - 1:
                    raise DDCTapeValidationError(
                        f"OEARS refusal M is terminal and cannot be followed by '{tokens[index + 1]}'."
                    )
            if token == "Z":
                if require_complete and index == len(tokens) - 1:
                    raise DDCTapeValidationError(
                        "Experimental refusal Z must be followed by T, got 'end-of-tape'."
                    )
                if index < len(tokens) - 1 and tokens[index + 1] != "T":
                    following = "end-of-tape" if index == len(tokens) - 1 else tokens[index + 1]
                    raise DDCTapeValidationError(
                        f"Experimental refusal Z must be followed by T, got '{following}'."
                    )
            if dialect_value == cls.EXPERIMENTAL_Z_V1 and index < len(tokens) - 1:
                following = tokens[index + 1]
                if following not in cls._EXPERIMENTAL_TRANSITIONS[token]:
                    raise DDCTapeValidationError(
                        f"Invalid experimental DDC transition '{token}·{following}'."
                    )
        return True

    @classmethod
    def validate_prefix(cls, tape: str, dialect: str = LEGACY_V1) -> bool:
        """Validate an incrementally emitted tape without requiring its terminus."""
        return cls._validate(tape, dialect, require_complete=False)

    @classmethod
    def validate(cls, tape: str, dialect: str = LEGACY_V1) -> bool:
        """Validate a complete tape under its declared versioned dialect."""
        return cls._validate(tape, dialect, require_complete=True)
