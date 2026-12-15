from __future__ import annotations

from omega_engine_governance.domain.swarm_control.chaos_falsifiers import (
    evaluate_chaos_transport_na,
)


def test_swarm_chaos_transport_na_refusal() -> None:
    # Moved file marked NOT_APPLICABLE must raise TransportReceiptError
    assert evaluate_chaos_transport_na("old/locus.py", "new/locus.py") is True
