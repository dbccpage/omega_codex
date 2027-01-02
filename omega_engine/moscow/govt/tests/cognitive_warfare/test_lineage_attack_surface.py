"""Unit tests for lineage-derived attack surface dynamic resolution."""

import pytest

from omega_engine_governance.anomalon_councils.lineage_attack_surface import (
    resolve_council_attack_surface,
)


def test_resolve_council_attack_surface_dynamic_derivation():
    """Verifies that council attack surfaces dynamically inherit from mentors and subtract anti-mentors."""
    # curious-council mentors: actor_logos_episteme, actor_nous_dianoia
    # curious-council anti_mentors: actor_thanatos_phylake (neutralizes pattern 3)
    surface = resolve_council_attack_surface("curious-council")

    assert surface["council_id"] == "curious-council"
    assert surface["derived_from_lineage"] is True
    assert len(surface["attack_vectors"]) > 0
    assert len(surface["immune_countermeasures"]) > 0
    assert "actor_logos_episteme" in surface["mentors"]
    assert "actor_thanatos_phylake" in surface["anti_mentors"]

    # Pattern 3 was neutralized by actor_thanatos_phylake
    assert (
        "cognitive_exploits:argument_exploit_patterns:3"
        not in surface["attack_vectors"]
    )
    # Pattern 1 and 2/4 from mentors remain
    assert (
        "cognitive_exploits:argument_exploit_patterns:1"
        in surface["attack_vectors"]
    )


def test_resolve_unknown_council_raises():
    with pytest.raises(ValueError, match="Unknown council ID"):
        resolve_council_attack_surface("nonexistent-council-999")
