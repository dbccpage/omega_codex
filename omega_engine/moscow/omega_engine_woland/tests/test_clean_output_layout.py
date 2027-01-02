"""Small real-native controls for fresh output names and preserved legacy custody."""
import json

from omega_engine_woland.domain.native import value
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.persistence import persist_bout_run_folder, reported_receipt_id


def test_fresh_public_writer_has_one_bound_ddc_tape_and_uns_uts(tmp_path):
    steps = [{"letter": "C", "operation_id": "output-layout-control", "witness": "Bounded output check"}]
    summary = {"task_key": "single-tape", "objective": "Keep actual action bytes", "work_status": "completed"}
    narrative = "# Universal Narrative\n\nActual bounded output control.\n"
    identity = reported_receipt_id(narrative, steps, summary, native_support=DefaultNativeOperationPort())
    summary["receipt_id"] = identity
    folder = persist_bout_run_folder(tmp_path, "single-tape", {"receipt_id": identity},
                                     narrative, steps, summary, native_support=DefaultNativeOperationPort()).unwrap()
    assert {path.name for path in folder.iterdir()} == {
        "uns.md", "uts.jsonl", "ddc.jsonl", "summary.json", "receipt.json", "mam"}
    assert {path.name for path in (folder / "mam").iterdir()} == {"mam.md", "mam.tex", "mam.pdf"}
    receipt = json.loads((folder / "receipt.json").read_text(encoding="utf-8"))
    assert receipt["mam_schema_version"] == "omega.woland.mam.v1"
    assert (folder / "mam" / "mam.pdf").read_bytes().startswith(b"%PDF-1.4")
    assert (folder / "uns.md").read_text(encoding="utf-8") == narrative
    rows = [json.loads(line) for line in (folder / "ddc.jsonl").read_text().splitlines()]
    assert [row["payload"] for row in rows] == steps
    assert rows[0]["sequence"] == 0 and rows[0]["parent_sha256"] is None
    assert value(DefaultNativeOperationPort(), "verify_reported_bundle", run_dir=str(folder)) == identity
    assert value(DefaultNativeOperationPort(), "recompute_receipt", run_dir=str(folder)) == identity


def test_retained_legacy_writer_and_reader_keep_historical_layout(tmp_path):
    folder = value(DefaultNativeOperationPort(), "persist", output_dir=str(tmp_path), run_key="historical-control",
                   receipt_json="{}", novella_md="Retained historical control\n",
                   steps_json='[{"letter":"C","witness":"historical byte control"}]',
                   summary_json='{"task_key":"historical-control"}')
    from pathlib import Path
    folder = Path(folder)
    before = {path.name: path.read_bytes() for path in folder.iterdir()}
    assert set(before) == {"novella.md", "dda_actions.jsonl", "ddc.jsonl", "summary.json", "receipt.json"}
    assert before["dda_actions.jsonl"] == before["ddc.jsonl"]
    assert value(DefaultNativeOperationPort(), "recompute_receipt", run_dir=str(folder))
    assert {path.name: path.read_bytes() for path in folder.iterdir()} == before
