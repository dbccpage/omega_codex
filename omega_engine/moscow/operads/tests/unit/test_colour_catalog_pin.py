"""Every Python copy of the ten span-sort colours equals the Rust colour catalog.

The one colour vocabulary is ``omega_operad_theory/catalog/operad_colours.v1.json``
(slice 7). Until the Python compilers retire, the copies below stay, but each is
pinned to the catalog's ``span_sort`` family, so a colour added on one side only
fails here by name.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
import json
from pathlib import Path

import pytest

_REPO = Path(__file__).resolve().parents[5]
_CATALOG = _REPO.joinpath(
    "omega_engine", "crates_rs", "omega_operad_theory", "catalog", "operad_colours.v1.json"
)

_COPIES = (
    ("omega_engine.moscow.operads.domain.operad.admitted_colours", "ADMITTED_FINITE_COLOURS"),
    ("omega_engine.moscow.operads.domain.ddc_execution.constants", "ADMITTED_FINITE_COLOURS"),
    ("omega_engine.moscow.operads.domain.planar_substitution_support", "OPERAD_COLOURS"),
    ("omega_engine.moscow.operads.infrastructure.legacy.models_support", "ADMITTED_COLOURS"),
    ("omega_engine.moscow.operads.skill_operad.domain.colours_support", "ADMITTED_FINITE_COLOURS"),
    ("omega_engine_operations.domain.packaging.skill_frontmatter_audit", "OPERAD_COLOURS"),
)


def _span_sort() -> list[str]:
    catalog = json.loads(_CATALOG.read_text(encoding="utf-8"))
    colours = catalog["families"]["span_sort"]["colours"]
    assert isinstance(colours, list)
    return [str(c) for c in colours]


@pytest.mark.parametrize(("module", "name"), _COPIES)
def test_python_copy_matches_rust_span_sort_family(module: str, name: str) -> None:
    copy = getattr(importlib.import_module(module), name)
    expected = set(_span_sort())
    got = set(copy)
    assert got == expected, (
        f"{module}.{name} differs from the colour catalog: "
        f"extra {sorted(got - expected)}, missing {sorted(expected - got)}"
    )
    assert len(copy) == len(expected), f"{module}.{name} repeats a colour"
