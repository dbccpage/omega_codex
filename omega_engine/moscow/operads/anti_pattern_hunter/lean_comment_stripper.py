"""Pure deterministic Lean 4 comment and string-literal stripper.

Handles arbitrarily nested ``/- ... -/`` block comments, ``--`` line comments,
and string literals with ``\\\\`` and ``\\"`` escapes so ``sorry`` tokens inside
comments or strings never produce false positives and ``/-`` inside strings or
line comments never corrupt comment nesting depth.

Repairs CM33(d). AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_?!'"


def strip_lean_comments_by_line(lines: Sequence[str]) -> list[str]:
    """Return one code-only string per input line with comments and strings blanked."""
    block_depth = 0
    in_string = False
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

            if in_string:
                if ch == "\\" and i + 1 < n:
                    i += 2
                elif ch == '"':
                    in_string = False
                    i += 1
                    out.append(" ")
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
                i += 1
                out.append(" ")
                continue

            out.append(ch)
            i += 1

        out_lines.append("".join(out))
        # Lean 4 string literals may span lines; keep in_string state as-is.
    return out_lines

