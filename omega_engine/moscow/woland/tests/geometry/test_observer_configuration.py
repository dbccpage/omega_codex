"""New-run geometry must not change historical brief bytes."""
import pytest
from pydantic import ValidationError

from omega_engine_woland.use_cases.teamwork import TeamworkBrief


def test_absent_geometry_keeps_the_legacy_wire_shape():
    brief = TeamworkBrief(deliverable="preserve the seed")
    wire = brief.model_dump(mode="json")
    assert "density_dimension" not in wire
    assert "forge_organization" not in wire
    assert "forge_preparation" not in wire
    assert TeamworkBrief.model_validate(wire).model_dump(mode="json") == wire


@pytest.mark.parametrize("dimension", [28, 128, 1024])
def test_explicit_geometry_and_disabled_forge_survive_round_trip(dimension):
    brief = TeamworkBrief(density_dimension=dimension, forge_organization=False)
    wire = brief.model_dump(mode="json")
    assert wire["density_dimension"] == dimension
    assert wire["forge_organization"] is False
    assert TeamworkBrief.model_validate(wire) == brief


@pytest.mark.parametrize("dimension", [27, 1025, True, 128.5])
def test_observer_dimension_is_a_bounded_integer(dimension):
    with pytest.raises(ValidationError):
        TeamworkBrief(density_dimension=dimension)
