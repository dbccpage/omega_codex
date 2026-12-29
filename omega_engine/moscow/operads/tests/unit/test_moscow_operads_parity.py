"""Parity checks for Moscow operads, OP-18 subcolours, TermsFacet, and Woland/PFP integration."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine.moscow.operads.application.token_diet_compiler import TokenDietCompiler
from omega_engine.moscow.operads.domain.errors import DomainInvariantError
from omega_engine.moscow.operads.domain.planar_substitution import (
    OPERAD_COLOURS,
    SETTLED_SUBCOLOURS,
    OperadOperation,
    PortColour,
    erase,
    parse_port,
    parse_subcolour,
    refines,
    substitute,
)
from omega_engine.moscow.operads.domain.value_objects import (
    AdmissionFacet,
    ContentDigest,
    DeclarationFacet,
    ExecutorBindingFacet,
    SchemaBindingFacet,
    SkillLifecycleV3,
    TermsFacet,
    ValidationFacet,
)
from omega_engine_pfp.domain.bounded_contexts.verification.contracts.staged_operad import (
    StageFrame,
    json_digest,
)
from omega_engine_pfp.domain.ports.operad_ports import OperadPortReceipt
from omega_engine_woland.infrastructure import live_openrouter_transport
from omega_engine_woland.infrastructure.typed_operad import operation_declarations

REPO_ROOT = Path(__file__).resolve().parents[5]
CANON_JSON = REPO_ROOT / "omega_engine/crates_rs/omega_operad_canon/canon/operad_canon.json"


def test_terms_facet_and_skill_lifecycle_v3_parity() -> None:
    assert [f.value for f in TermsFacet] == ["Unheld", "Held", "Retired"]
    assert TermsFacet.from_legacy_name("Unadmitted") is TermsFacet.UNHELD
    assert TermsFacet.from_legacy_name("Admitted") is TermsFacet.HELD
    assert TermsFacet.from_legacy_name("Retired") is TermsFacet.RETIRED
    with pytest.raises(ValueError):
        TermsFacet.from_legacy_name("Promoted")

    lifecycle = SkillLifecycleV3.with_terms(
        declaration=DeclarationFacet.DECLARED,
        schema_binding=SchemaBindingFacet.BOUND,
        executor_binding=ExecutorBindingFacet.BOUND,
        validation=ValidationFacet.VALIDATED,
        terms=TermsFacet.HELD,
        schema_digest=ContentDigest.sha256("a" * 64),
        executor_digest=ContentDigest.sha256("b" * 64),
    )
    assert lifecycle.terms is TermsFacet.HELD
    assert lifecycle.admission is AdmissionFacet.ADMITTED
    assert lifecycle.is_held is True

    with pytest.raises(DomainInvariantError):
        SkillLifecycleV3.with_terms(
            declaration=DeclarationFacet.ABSTRACT,
            schema_binding=SchemaBindingFacet.BOUND,
            executor_binding=ExecutorBindingFacet.BOUND,
            validation=ValidationFacet.VALIDATED,
            terms=TermsFacet.HELD,
        )


def test_op18_eight_settled_subcolours_and_erasure() -> None:
    expected = {
        "Audit.hype_hits",
        "Audit.lint_diff",
        "Audit.sfh_findings",
        "Audit.shadow_violations",
        "Audit.layout_findings",
        "Audit.verdict",
        "Code.purged",
        "Ledger.source_hashes",
    }
    assert SETTLED_SUBCOLOURS == expected
    assert len(SETTLED_SUBCOLOURS) == 8

    for sub in sorted(SETTLED_SUBCOLOURS):
        parsed = parse_subcolour(sub)
        assert parsed.is_ok
        port = parsed.unwrap()
        assert isinstance(port, PortColour)
        base = sub.split(".", 1)[0]
        assert erase(port).unwrap() == base
        assert refines(sub, base) is True

    assert parse_port("Code").unwrap().is_subcolour is False
    assert parse_subcolour("Code").is_err
    assert parse_port("Audit.unknown_sub").is_err
    assert parse_port("Bogus").is_err
    assert len(OPERAD_COLOURS) == 10


def test_operad_operation_terms_and_token_diet_receipt() -> None:
    outer = OperadOperation(
        "verify",
        ("Code.purged", "Contract"),
        "Audit.verdict",
        holds_on=("term.c10",),
        supplies_terms=("provider.outer",),
    )
    inner = OperadOperation(
        "purge",
        ("State",),
        "Code.purged",
        holds_on=("term.purge",),
        supplies_terms=("provider.inner",),
    )
    composed = substitute(outer, 0, inner).unwrap()
    assert composed.source_colours == ("State", "Contract")
    assert composed.holds_on == ("term.c10", "term.purge")
    assert composed.supplies_terms == ("provider.outer", "provider.inner")
    receipt = composed.to_receipt("rec-op-1")
    assert receipt["authority_effect"] == "None"
    assert receipt["holds_on"] == ["term.c10", "term.purge"]

    compiler = TokenDietCompiler()
    res = compiler.compile_with_witness(
        [{"id": "a", "idempotent": True}, {"id": "a", "idempotent": True}],
        holds_on=("term.diet",),
        supplies_terms=("compiler.diet",),
    )
    diet_receipt = res.to_receipt("rec-diet-1")
    assert diet_receipt["holds_on"] == ["term.diet"]
    assert diet_receipt["supplies_terms"] == ["compiler.diet"]
    assert diet_receipt["authority_effect"] == "None"


def test_canon_json_obs04_and_python_contracts_parity() -> None:
    canon = json.loads(CANON_JSON.read_text(encoding="utf-8"))
    types_by_id = {row["id"]: row for row in canon["types"]}

    assert types_by_id["lifecycle_terms"]["status"] == "SETTLED"
    assert types_by_id["lifecycle_terms"]["values"] == ["Unheld", "Held", "Retired"]
    assert types_by_id["operand_ddc_motif"]["status"] == "SETTLED"
    assert "CP" not in types_by_id["operand_ddc_motif"]["values"]
    assert "CM" in types_by_id["operand_ddc_motif"]["values"]
    assert types_by_id["operand_colour"]["status"] == "SETTLED"
    assert types_by_id["obstruction_class"]["status"] == "SETTLED"
    assert set(types_by_id["operad_subcolour"]["values"]) == SETTLED_SUBCOLOURS

    seed = {"task": "parity"}
    frame = StageFrame(
        stages=(1,),
        completed_count=0,
        demo_id="demo-parity",
        original_seed=seed,
        original_seed_sha256=json_digest(seed),
    )
    stage_receipt = frame.to_terms_receipt(
        holds_on=("term.stage",), supplies_terms=("pfp.stage",)
    )
    assert stage_receipt["authority_effect"] == "None"
    port_receipt = OperadPortReceipt(
        receipt_id="port-rec-1",
        holds_on=("term.port",),
        supplies_terms=("pfp.port",),
    )
    assert port_receipt.authority_effect == "None"

    decls = operation_declarations()
    assert all(op.lifecycle.terms is TermsFacet.UNHELD for op in decls)
    assert all(op.lifecycle.admission is AdmissionFacet.UNADMITTED for op in decls)
    assert hasattr(live_openrouter_transport, "LiveOpenRouterSymbolGameTransport")
