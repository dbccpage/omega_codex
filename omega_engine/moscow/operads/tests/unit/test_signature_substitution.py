import pytest

from omega_engine.moscow.operads.domain.operad.signature_substitution import check_operad_compose


def test_signature_substitution_preserves_planar_order_and_rejects_mismatch():
    assert check_operad_compose((("A", "B", "C"), "D"), 1, (("X", "Y"), "B")) == (
        ("A", "X", "Y", "C"),
        "D",
    )
    with pytest.raises(ValueError, match="slot color mismatch"):
        check_operad_compose((("A",), "B"), 0, (("X",), "C"))
    with pytest.raises(ValueError, match="slot color mismatch"):
        check_operad_compose((("A",), "B"), 1, (("X",), "A"))
