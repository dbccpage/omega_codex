"""Integration tests verifying end-to-end receipt generation for Prompt Civ adapters under OEOS.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_operating_system.adapters.prompt_civ.integration import (
    PromptCivIntegrationReceiptV1,
    PromptCivIntegrationRunnerV1,
)


def test_prompt_civ_simulated_integration_receipt_generation(tmp_path: Path) -> None:
    """Verify that a simulated event sequence runs end-to-end and yields a valid receipt."""
    runner = PromptCivIntegrationRunnerV1(event_log_dir=tmp_path, cas_dir=tmp_path)
    receipt = runner.run_simulated_integration()

    assert isinstance(receipt, PromptCivIntegrationReceiptV1)
    assert receipt.receipt_id.startswith("rcpt_prompt_civ_sim_")
    assert receipt.receipt_sha256.startswith("sha256:")
    assert receipt.event_count == 3
    assert receipt.cas_objects_count == 2
    assert receipt.genomes_count == 2
    assert receipt.occurrences_count == 2
    assert receipt.lineage_edges_count == 1
    assert receipt.rank_certificates_verified == 1
    assert receipt.antibodies_armed_count == 1
    assert receipt.recovered_projections_count == 2
    assert receipt.is_consistent is True
    assert receipt.authority_effect == "None"


def test_prompt_civ_live_integration_receipt_generation(tmp_path: Path) -> None:
    """Verify that live intelligence records ingest and yield a deterministic receipt."""
    intelligence = tmp_path / "intelligence"
    intelligence.mkdir()
    raw = b'{ "packet_id": "p1", "prompt_id": "genome-recorded", "run_id": "run1" }\n'
    packets = intelligence / "nara/legacy/unified_oe_packets.jsonl"
    packets.parent.mkdir(parents=True)
    packets.write_bytes(raw)
    runner = PromptCivIntegrationRunnerV1(
        intelligence_root=intelligence, event_log_dir=tmp_path / "events", cas_dir=tmp_path / "cas",
    )
    receipt = runner.run_live_integration()

    assert isinstance(receipt, PromptCivIntegrationReceiptV1)
    assert receipt.receipt_id.startswith("rcpt_prompt_civ_live_")
    assert receipt.receipt_sha256.startswith("sha256:")
    assert receipt.cas_objects_count >= 1
    assert receipt.recovered_projections_count >= 1
    assert receipt.is_consistent is True
    assert receipt.authority_effect == "None"
    assert receipt.metadata is not None
    assert receipt.metadata["antibodies_indexed"] >= 0
    assert receipt.metadata["antibodies_refused"] >= 0
    assert receipt.rank_certificates_verified == 0
    assert receipt.antibodies_armed_count == 0
    assert receipt.genomes_count == 0
    assert receipt.lineage_edges_count == 0
    assert receipt.occurrences_count == 0
    assert packets.read_bytes() == raw
    assert [p.read_bytes() for p in (tmp_path / "cas").iterdir()] == [raw]
    projected = runner.projection_engine.recover_from_crash()
    assert projected["genome-recorded"].pass_count == 0
    assert json.loads(raw)["prompt_id"] in projected
