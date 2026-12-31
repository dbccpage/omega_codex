"""AlephIR `type_tree` -> prefix token list (the model's input language).

Constants keep their full names; universe levels are dropped; bound variables are de
Bruijn indices. The target's own name never appears (a statement cannot mention its
own constant), and `build` asserts it.

AuthorityEffect: None.
"""
from __future__ import annotations

from typing import Any

from aleph_ir.domain.ir import _name_str

MAX_VAR = 31


def _is_zero_level(lvl: Any) -> bool:
    return lvl in ("z", ["z"], 0, None) or (isinstance(lvl, list) and lvl[:1] == ["z"])


def tokens(tree: Any) -> list[str]:
    out: list[str] = []
    stack: list[Any] = [tree]
    while stack:
        node = stack.pop()
        if isinstance(node, str):
            out.append(node)
            continue
        if not isinstance(node, list) or not node:
            out.append("?")
            continue
        tag = node[0]
        if tag == "c":
            out.append("c:" + _name_str(node[1]))
        elif tag == "v":
            i = node[1] if isinstance(node[1], int) else MAX_VAR + 1
            out.append(f"v{min(i, MAX_VAR + 1)}")
        elif tag == "@":
            out.append("@")
            stack.extend([node[2], node[1]])
        elif tag in ("pi", "lam"):
            out.append("Π" if tag == "pi" else "λ")
            out.append(f"b{node[1]}")
            stack.extend([node[3], node[2]])
        elif tag == "let":
            out.append("let")
            stack.extend([node[4], node[3], node[2]])
        elif tag == "sort":
            out.append("Prop" if _is_zero_level(node[1]) else "Type")
        elif tag == "lit":
            val = node[-1]
            out.append(f"lit:{val}" if isinstance(val, int) and 0 <= val <= 16 else "lit")
        elif tag == "proj":
            out.append("proj:" + _name_str(node[1]))
            out.append(f"i{node[2]}")
            stack.append(node[3])
        else:
            out.append(f"?{tag}")
    return out
