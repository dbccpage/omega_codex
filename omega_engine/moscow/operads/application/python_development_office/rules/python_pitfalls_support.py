from __future__ import annotations

import ast
from omega_engine.moscow.operads.application.python_development_office.ast_utils import (
    get_decorator_names,
    has_len_call_in_args,
)
from omega_engine.moscow.operads.application.python_development_office.rules.base import (
    AstRule,
    RuleContext,
)

BUILTIN_SHADOW_NAMES = frozenset(
    {
        "list",
        "dict",
        "str",
        "sum",
        "max",
        "min",
        "int",
        "len",
        "type",
        "set",
        "map",
        "filter",
        "id",
        "all",
        "any",
        "input",
        "open",
        "range",
        "dir",
        "bytes",
        "tuple",
        "bool",
        "float",
        "format",
    }
)
MUTATING_METHODS = frozenset(
    {"sort", "reverse", "append", "extend", "insert", "pop", "remove", "clear"}
)
