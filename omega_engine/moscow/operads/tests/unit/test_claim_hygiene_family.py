"""Canonical family projections bind the same existing operation vocabulary."""
from pathlib import Path
from omega_engine.moscow.operads.contracts.claim_hygiene_v1 import OPERATIONS, GUARD, parse_operation
from omega_engine_woland.infrastructure.claim_hygiene_runtime import ClaimHygieneRuntime
import pytest

ROOT=next(p for p in Path(__file__).resolve().parents if (p/"pyproject.toml").is_file())

def test_canonical_declarations_generate_native_inventory_and_typed_colours():
    family=ClaimHygieneRuntime(ROOT).family
    assert [str(d.operations[0].operation_id) for d in family.documents]==list(OPERATIONS)
    assert [op.op_id for op in family.inventory.skills[0].ops]==list(OPERATIONS)
    hits=family.documents[0].operations[0].output
    suggestions=family.documents[3].operations[0].output
    assert str(hits.colour_id)==str(suggestions.colour_id)=="Audit"
    assert hits.schema_ref!=suggestions.schema_ref and hits.validator_ref!=suggestions.validator_ref
    assert family.inventory.skills[0].anti_ops[0].op_id==GUARD
    for doc in family.documents:
        assert parse_operation((ROOT/doc.source_relative_path).read_bytes()).operation_id==str(doc.operations[0].operation_id)

def test_sources_cannot_select_python_imports():
    raw=(ROOT/"omega_engine_operads/catalog/contracts/v1/glossa_prose.json").read_bytes()
    import json
    value=json.loads(raw)
    value["python_import"]="arbitrary.module"
    with pytest.raises(ValueError): parse_operation(json.dumps(value).encode())

def test_typed_native_composition_matches_direct_baseline():
    runtime=ClaimHygieneRuntime(ROOT)
    paper={"paper.md":"Supports: finite examples. Does not support: generalization. Narrowest claim: lexical audit. Next test: replay.\n\nUniversal result."}
    code={"code.py":"# flawless\nx=1"}
    run=runtime.run(paper,code)
    assert run["status"]=="COMPLETED" and run["output"]==runtime.direct(paper,code)
    assert len(run["output"]["suggestions"])==2
    assert all(s["applied"] is False for s in run["output"]["suggestions"])
