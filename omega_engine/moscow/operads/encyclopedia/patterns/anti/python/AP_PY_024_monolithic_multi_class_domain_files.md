---
pattern_id: AP_PY_024
name: monolithic_multi_class_domain_files
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_PY_024_single_class_per_file_domain_partitioning
language: python
authority_effect: None
---

# Anti-Pattern: Monolithic Multi-Class Domain Files (`AP_PY_024`)

## Description

Grouping multiple distinct domain entities, records, value objects, or domain events together in a single monolithic file (e.g. `records.py`, `domain_events.py`) creates merge hot-spots, encourages fuzzy domain boundaries, obscures individual class lifecycle and dependencies, and makes granular static analysis and testing cumbersome.

## Detection Signature

- Python domain files containing more than one primary domain entity, value object, or event class declaration.
- Broad aggregate modules exporting 5+ distinct domain models in a single source file.

## Hazard & Failure Mode

- Induces unnecessary circular imports when unrelated modules import distinct subsets of classes from the same file.
- Increases merge conflict surface during collaborative feature delivery.
- Violates Single Responsibility Principle at the file and module boundary.

## Dual Healthy Pattern

See [HP_PY_024_single_class_per_file_domain_partitioning](../../helpful/python/HP_PY_024_single_class_per_file_domain_partitioning.md).
