---
pattern_id: HP_PY_024
name: single_class_per_file_domain_partitioning
category: helpful_pattern
operad_type: Morphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: AP_PY_024_monolithic_multi_class_domain_files
language: python
authority_effect: None
---

# Helpful Pattern: Single-Class-Per-File Domain Partitioning (`HP_PY_024`)

## Description

Each domain entity, value object, and domain event lives in its own dedicated module file named identically in snake_case. Aggregate domain packages export public symbols explicitly in `__init__.py` using `__all__`, and preserve legacy module names as lightweight re-export shims for seamless backwards compatibility.

## Implementation Pattern

```python
# 1. Dedicated file per class: domain/events/estate_captured_v3.py
from dataclasses import dataclass
from .domain_event_v3 import DomainEventV3

@dataclass(frozen=True)
class EstateCapturedV3(DomainEventV3):
    ...

# 2. Package entry point: domain/events/__init__.py
from .domain_event_v3 import DomainEventV3
from .estate_captured_v3 import EstateCapturedV3
from .catalog_compiled_v3 import CatalogCompiledV3

__all__ = [
    "DomainEventV3",
    "EstateCapturedV3",
    "CatalogCompiledV3",
]

# 3. Legacy compatibility shim: domain/events/domain_events.py
from .domain_event_v3 import DomainEventV3
from .estate_captured_v3 import EstateCapturedV3

__all__ = [
    "DomainEventV3",
    "EstateCapturedV3",
]
```

## Benefits

- Prevents circular dependency cycles between domain concepts.
- Makes code navigation, code reviews, and git diffs clear and localized.
- Maintains 100% backwards compatibility with external importers via explicit re-exports.
- Simplifies testing and mock injection for individual domain classes.
