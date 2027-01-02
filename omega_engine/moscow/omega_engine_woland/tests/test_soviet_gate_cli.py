"""The Soviet gate CLI is the composition root that operations cannot be."""

from __future__ import annotations

from pathlib import Path

from omega_engine_woland.domain.qa_evidence import QaReceiptFactory
from omega_engine_woland.entrypoints import soviet_gate_cli


def test_cli_binds_the_woland_factory(monkeypatch, tmp_path: Path) -> None:
    seen: dict[str, object] = {}

    class Runner:
        def __init__(
            self,
            repo_root: Path,
            receipts: QaReceiptFactory,
            lock_factory: object,
        ) -> None:
            seen["root"] = repo_root
            seen["receipts"] = receipts
            seen["lock_factory"] = lock_factory

        def execute_and_emit_receipt(self, json_output: Path, markdown_output: Path) -> object:
            seen["outputs"] = (json_output, markdown_output)
            receipts = seen["receipts"]
            assert isinstance(receipts, QaReceiptFactory)
            audit = type("Audit", (), {"soviet_veto_status": receipts.veto_status_clean()})()
            return type("Receipt", (), {"status": receipts.receipt_status_passed(), "soviet_audit": audit})()

    monkeypatch.setattr(soviet_gate_cli, "SovietGateRunner", Runner)
    json_path = tmp_path / "receipt.json"
    md_path = tmp_path / "receipt.md"
    code = soviet_gate_cli.main(
        ["--json-output", str(json_path), "--markdown-output", str(md_path)]
    )
    assert code == 0
    assert type(seen["receipts"]) is QaReceiptFactory
    assert seen["root"] == Path(soviet_gate_cli.__file__).resolve().parents[2]
    assert seen["lock_factory"].__class__.__name__ == "AdvisoryFileLockFactory"
    assert seen["outputs"] == (json_path, md_path)


def test_operations_entrypoint_stays_outside_woland(capsys) -> None:
    from omega_engine_operations.use_cases.verification.soviet_gate_runner import main

    code = main(["--json-output", "receipt.json", "--markdown-output", "receipt.md"])
    assert code == 1
    assert "omega_engine_woland.entrypoints.soviet_gate_cli" in capsys.readouterr().err
