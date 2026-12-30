"""Pure deterministic Lean 4 comment and string-literal stripper.

Handles arbitrarily nested ``/- ... -/`` block comments, ``--`` line comments,
and string literals with ``\\\\`` and ``\\"`` escapes so ``sorry`` tokens inside
comments or strings never produce false positives and ``/-`` inside strings or
line comments never corrupt comment nesting depth.  Raw strings (``r"..."`` and
``r#"..."#``) have no escapes, so a backslash before the closing quote does not
keep the string open.  The holes of an interpolated string (``s!"{x}"``) are code
and are kept.

Whether ``"...{"`` is interpolated depends on the syntax before it.  The openers of
core Lean and an adjacent ``name!"`` are recognized; a macro that interpolates a
plain string after some other word is not.

Repairs CM33(d). AuthorityEffect: None.
"""

from __future__ import annotations

import re
from collections.abc import Sequence

_STRING_MARK = "\0"
_INTERPOLATION_OPENER = re.compile(
    r"""(?:
        (?<![\w.]) (?:[smf]|println|report\w*) ! \s*
      | (?<![\w.]) (?!panic!) \w+ !
      | \b (?:dbg_trace|throwError) \s*
      | \b (?:throwErrorAt|throwNamedError(?:At)?|log\w*Named\w*) \s [^\n\0]* \n? \s*
      | \b (?:trace|trace_goal|Macro\.trace|aesop_trace!) \[ [^\]\n]* \] \s*
    )\Z""",
    re.VERBOSE,
)


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_?!'"


def _raw_string_hashes(line: str, i: int) -> int | None:
    """Number of ``#`` marks when a raw string literal opens at ``line[i]``, else None."""
    if line[i] != "r" or (i > 0 and (_is_ident_char(line[i - 1]) or line[i - 1] == ".")):
        return None
    j = i + 1
    while j < len(line) and line[j] == "#":
        j += 1
    return j - i - 1 if j < len(line) and line[j] == '"' else None


def strip_lean_comments_by_line(lines: Sequence[str]) -> list[str]:
    """Return one code-only string per input line with comments and strings blanked."""
    block_depth = 0
    in_string = False
    interpolated = False
    raw_hashes: int | None = None
    holes: list[int] = []  # open interpolation holes, each with its count of inner braces
    recent = ""  # code read so far, with strings marked, to recognize an opener
    out_lines: list[str] = []

    for line in lines:
        n = len(line)
        i = 0
        out: list[str] = []
        while i < n:
            ch = line[i]
            nxt = line[i + 1] if i + 1 < n else ""

            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                elif ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                    if block_depth == 0:
                        out.append(" ")
                else:
                    i += 1
                continue

            if raw_hashes is not None:
                closing = '"' + "#" * raw_hashes
                if line.startswith(closing, i):
                    i += len(closing)
                    raw_hashes = None
                    out.append(" ")
                else:
                    i += 1
                continue

            if in_string:
                if ch == "\\" and i + 1 < n:
                    i += 2
                elif ch == '"':
                    in_string = False
                    i += 1
                    out.append(" ")
                    recent += _STRING_MARK
                elif ch == "{" and interpolated:
                    in_string = False
                    holes.append(0)
                    i += 1
                    out.append(" ")
                    recent += _STRING_MARK
                else:
                    i += 1
                continue

            if ch == "-" and nxt == "-":
                out.append(" ")
                break
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
                out.append(" ")
                continue
            hashes = _raw_string_hashes(line, i)
            if hashes is not None:
                raw_hashes = hashes
                i += hashes + 2
                out.append(" ")
                recent += _STRING_MARK
                continue
            if ch == "'" and (i == 0 or not _is_ident_char(line[i - 1])):
                if i + 3 < n and line[i + 1] == "\\" and line[i + 3] == "'":
                    i += 4
                    out.append(" ")
                    continue
                if i + 2 < n and line[i + 1] != "\\" and line[i + 1] != "'" and line[i + 2] == "'":
                    i += 3
                    out.append(" ")
                    continue
            if ch == '"':
                in_string = True
                interpolated = _INTERPOLATION_OPENER.search(recent[-200:]) is not None
                i += 1
                out.append(" ")
                continue
            if holes and ch == "{":
                holes[-1] += 1
            elif holes and ch == "}":
                if holes[-1] == 0:
                    holes.pop()
                    in_string = interpolated = True
                    i += 1
                    out.append(" ")
                    continue
                holes[-1] -= 1

            out.append(ch)
            recent += ch
            i += 1

        out_lines.append("".join(out))
        recent = recent[-200:] + "\n"
        # Lean 4 string literals may span lines; keep in_string state as-is.
    return out_lines
