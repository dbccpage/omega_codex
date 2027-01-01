---
pattern_id: HP_PY_020
name: explicit_static_reexports
category: helpful_pattern
operad_type: Morphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: AP_PY_020_dynamic_namespace_wildcard_injection
language: python
authority_effect: None
---

# Helpful Pattern: Explicit Static Re-exports (`HP_PY_020`)

## Description

Package entry points, facades, and run-roots declare explicit imports of public classes, schemas, and functions, and expose them through an explicit, statically-analyzable `__all__` sequence.

## Implementation Pattern

```python
"""Canonical package entry point."""

from __future__ import annotations

from .domain_aggregate import MyAggregateRoot
from .domain_events import MyDomainEvent
from .domain_wire import MY_WIRE_SCHEMA, RefusalCode

__all__ = [
    "MY_WIRE_SCHEMA",
    "MyAggregateRoot",
    "MyDomainEvent",
    "RefusalCode",
]
```

## Benefits

- Full compatibility with static linters (`ruff`, `flake8`) and type checkers (`mypy`).
- Immediate autocomplete and accurate jump-to-definition in developer IDEs.
- Zero accidental namespace leakage of internal variables or standard library modules.
- Enforces Clean Architecture boundary clarity.
- Satisfies `RULE_PYTHON_NO_DYNAMIC_NAMESPACE_INJECTION_001`.
