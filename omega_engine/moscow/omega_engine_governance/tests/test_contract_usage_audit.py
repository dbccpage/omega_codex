"""Pruning respects real references, symbolic dependencies and explicit custody."""
import json
import subprocess

import yaml

from omega_engine_governance.contracts.usage_audit import CORPORA, ROOT, census


def test_reachable_declarations_stay_and_unrooted_cycles_can_go(tmp_path):
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    base = tmp_path / CORPORA[0]
    base.mkdir(parents=True)
    def document(name, kind="math_contract", status="mathematical_wip", **extra):
        path = base / f"{name}.contract.yaml"
        path.write_text(yaml.safe_dump({"schema_version": "omega.contract.v1", "contract_id": f"urn:test:{name}:v1", "title": name,
            "kind": kind, "status": status, **extra}))
        return path.relative_to(tmp_path).as_posix()
    required = document("ActionLicense")
    root = document("Engine", "execution_contract", "active", dependencies={"runtime_required": ["ActionLicense"]})
    used = document("Used")
    image = document("UsedImage")
    dead_a = document("DeadA", dependencies={"contracts": ["urn:test:DeadB:v1"]})
    dead_b = document("DeadB", dependencies={"contracts": ["urn:test:DeadA:v1"]})
    old = document("HistoryOnly")
    (tmp_path / "caller.rs").write_text('const CONTRACT: &str = "urn:test:Used:v1"; use contract_images::UsedImageContract;')
    receipt = tmp_path / "app/receipts/old.json"
    receipt.parent.mkdir(parents=True)
    receipt.write_text(json.dumps({"contract_id": "urn:test:HistoryOnly:v1"}))
    rows = {row["path"]: row for row in census(tmp_path)["contracts"]}
    assert {p for p, row in rows.items() if row["decision"] == "retain"} == {required, root, used, image}
    assert {p for p, row in rows.items() if row["decision"] == "delete"} == {dead_a, dead_b, old}
    assert rows[required]["reason"] == "contract_dependency"


def test_pruning_has_an_exact_before_and_after_population():
    receipt = ROOT / "omega_engine_governance/receipts/contract_usage_20261014.jsonl"
    header, *rows = [json.loads(line) for line in receipt.read_text().splitlines()]
    assert len(rows) == header["before"]
    assert len({row["path"] for row in rows}) == len(rows)
    removed = {row["path"] for row in rows if row["decision"] == "delete"}
    assert len(removed) == header["deleted"]
    assert all(not (ROOT / path).exists() for path in removed)
    current = {p.relative_to(ROOT).as_posix() for corpus in CORPORA for p in (ROOT / corpus).rglob("*.yaml")}
    assert current == {row["path"] for row in rows} - removed
    assert all(len(row["sha256"]) == 64 for row in rows)
