"""The PFP-flavoured operad has one canonical OEOP owner."""
from importlib.util import find_spec
from pathlib import Path

from omega_engine.moscow.operads.domain.pfp_operad import (
    ConstructiveMorphism,
    PolarizedOperadTriad,
    Polarity,
)
from omega_engine.moscow.operads.domain.pfp_operad.specification import SourceDocument
from omega_engine_woland.infrastructure.operad_contracts import SourceDocument as WireSourceDocument


def test_pfp_operad_is_owned_by_oeop_and_shared_with_woland():
    assert find_spec("omega_engine_pfp.domain.operad") is None
    spec = find_spec("omega_engine.moscow.operads.domain.pfp_operad")
    assert spec is not None and spec.origin is not None
    assert Path(spec.origin).parts[-6:] == (
        "omega_engine",
        "moscow",
        "operads",
        "domain",
        "pfp_operad",
        "__init__.py",
    )
    assert WireSourceDocument is SourceDocument
    assert ConstructiveMorphism.__module__.startswith("omega_engine.moscow.operads.domain.pfp_operad.")
    assert PolarizedOperadTriad.__module__.startswith("omega_engine.moscow.operads.domain.pfp_operad.")
    assert Polarity.__module__.startswith("omega_engine.moscow.operads.domain.pfp_operad.")
