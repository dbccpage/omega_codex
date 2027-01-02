"""Native Born-port migration custody, not physical or whole-campaign evidence."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

from omega_engine_operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[3]
MIGRATION = ROOT / "omega_engine_operations/receipts/historical_evidence_20261011/omega_campaign/born_native_migration_001/migration.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(path, source=None):
    source = source or read()["source_commit_before_changes"]
    return subprocess.check_output(["git", "cat-file", "blob", source + ":" + path], cwd=ROOT)


def test_born_declaration_identity_and_legacy_oracle_bytes_are_preserved():
    migration = read()
    assert migration["authority_effect"] == "None"
    path = migration["mathematical_contract"]["path"]
    raw = (ROOT / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == migration["mathematical_contract"]["sha256"]
    assert raw == blob(path)
    doc = _document(raw, path)
    assert doc["contract_id"] == "urn:omega:math:born_probabilities:v1.0.0"
    assert doc["descriptor"]["authority_effect"] == "none"
    legacy = migration["legacy"]["path"]
    assert (ROOT / legacy).read_bytes() == blob(legacy)


def test_born_port_pins_its_native_file_contracts_and_executable_witness_names():
    migration = read()
    # The migration is historical custody, not a freeze on later source changes.
    # Current bindings are checked separately below and by the native audit.
    receipt = json.loads((ROOT / "omega_engine_operations/receipts/historical_evidence_20261011/omega_campaign/born_native_001/index.json").read_bytes())
    source = receipt["source_commit"]
    # binding_path names the file as it was at the pinned source commit and is
    # used only for that Git-object lookup; the current-tree read below uses a
    # separate locator for the file's post-decomposition home.
    binding_path = "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"
    bindings = json.loads(blob(binding_path, source))
    current_binding_path = "omega_engine/moscow/govt/contracts/contracts_oe/omega_contracts/reviewed_source_bindings.v1.json"
    current = json.loads((ROOT / current_binding_path).read_bytes())
    assert source == "a477befecafdd9b3588f3573342f9e651439420c"
    assert blob("omega_engine_operations/receipts/historical_evidence_20261011/omega_campaign/born_native_migration_001/migration.json", source) == MIGRATION.read_bytes()
    assert len(migration["source_bindings"]) == 3
    for row in migration["source_bindings"]:
        assert row in bindings
        raw = blob(row["source"], source)
        document = blob(row["document"], source)
        assert hashlib.sha256(raw).hexdigest() == row["source_sha256"]
        assert hashlib.sha256(document).hexdigest() == row["document_sha256"]
        doc = _document(document, row["document"])
        assert doc["contract_id"] == row["contract_id"] and doc["file"] == row["declared_file"]
        assert doc["authority_effect"] == "none" and doc["does_not_own"]
        for marker in doc["required_substrings"]:
            assert marker.encode() in raw
        for node in doc["required_tests"]:
            assert re.search(rb"#\[test\]\s*fn\s+" + re.escape(node.rsplit("::", 1)[-1].encode()) + rb"\(", raw)
        present = [r for r in current if r["source"] == row["source"]]
        assert len(present) == 1
        assert present[0]["contract_id"] == row["contract_id"]
        for path_key, hash_key in (("source", "source_sha256"), ("document", "document_sha256")):
            assert hashlib.sha256((ROOT / present[0][path_key]).read_bytes()).hexdigest() == present[0][hash_key]


def test_born_literal_importer_inventory_replays_the_named_before_commit():
    migration = read()
    source = migration["source_commit_before_changes"]
    result = subprocess.run(
        ["git", "grep", "-l", "-z", "-F", "functional.born_probabilities", source, "--", "*.py", "*.rs", "*.yml"],
        cwd=ROOT, capture_output=True, check=False,
    )
    assert result.returncode == 0
    actual = [p.decode("utf-8").split(":", 1)[1] for p in result.stdout.split(b"\0") if p]
    assert actual == migration["legacy"]["literal_importer_files"] == ["omega_engine/_tests_unit/test_omega_functional_audit.py"]
    assert migration["open_obligations"] and "quantum_hardware" in migration["native_api_nonclaims"]
