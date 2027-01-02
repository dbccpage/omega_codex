"""Contract declarations cannot certify candidate execution or pilot evidence."""

from types import SimpleNamespace

import pytest

from omega_engine_pfp.domain.contracts.contracts import ContractSpec
from omega_engine_pfp.domain.shared_kernel.result import RefusalCode
from omega_engine_pfp.domain.value_objects.identifiers import NormalFormId, PilotId
from omega_engine_pfp.entrypoints.cli.pfp import main
from omega_engine_pfp.infrastructure.storage import PfpFileSystemStorageAdapter
from omega_engine_pfp.use_cases.verify_contracts import VerifyPfpContractsUseCase


def _declared_catalog(*ids):
    """Storage holding normal-form declarations only, with no candidate or checker."""
    declarations = [SimpleNamespace(identity=SimpleNamespace(id=i)) for i in ids]
    return SimpleNamespace(list_normal_form_contracts=lambda: declarations)


def test_public_verification_refuses_without_a_normal_form_catalog(capsys):
    # The normal-form contracts moved to simplex-normal-forms; PFP ships none.
    assert main(["verify-contracts"]) == 1
    captured = capsys.readouterr()
    assert "PASS" not in captured.out
    assert "CATALOG_UNAVAILABLE" in captured.err


@pytest.mark.parametrize("method", ["verify_all", "verify_all_normal_forms"])
def test_catalog_parsing_is_not_semantic_verification(method):
    use_case = VerifyPfpContractsUseCase(_declared_catalog("nf.coda.eqnf"))
    result = getattr(use_case, method)()
    assert result.is_err
    assert result.unwrap_err().code == RefusalCode.HOST_VERIFIER_UNAVAILABLE
    assert result.unwrap_err().authority_effect == "None"


@pytest.mark.parametrize("method", ["verify_all", "verify_all_normal_forms"])
def test_empty_catalog_cannot_succeed(method):
    use_case = VerifyPfpContractsUseCase(SimpleNamespace(list_normal_form_contracts=lambda: []))
    result = getattr(use_case, method)()
    assert result.is_err
    assert result.unwrap_err().code == RefusalCode.CATALOG_UNAVAILABLE


@pytest.mark.parametrize("typed_id", ["nf.coda.eqnf", NormalFormId("nf.coda.eqnf")])
def test_normal_form_identity_does_not_supply_candidate_or_checker(typed_id):
    use_case = VerifyPfpContractsUseCase(_declared_catalog("nf.coda.eqnf"))
    result = use_case.verify_normal_form(typed_id)
    assert result.is_err
    assert result.unwrap_err().code == RefusalCode.HOST_VERIFIER_UNAVAILABLE
    if isinstance(typed_id, NormalFormId):
        assert use_case.execute(typed_id) == result


@pytest.mark.parametrize("typed_id", ["nf.example.contract", NormalFormId("nf.example.contract"), PilotId("nf.example.contract")])
def test_contract_predicates_are_declarations_not_executed_proofs(typed_id):
    specification = ContractSpec(
        contract_id="nf.example.contract", title="Unexecuted obligation",
        invariants=["1 / 0"], winning_condition="candidate meets original obligation",
    )
    requested = []

    def load(identifier):
        requested.append(identifier)
        return specification

    use_case = VerifyPfpContractsUseCase(SimpleNamespace(load_contract_spec=load))
    result = use_case.verify_contract(typed_id)
    assert result.is_err
    assert result.unwrap_err().code == RefusalCode.HOST_VERIFIER_UNAVAILABLE
    assert requested == ["nf.example.contract"]
    if not isinstance(typed_id, NormalFormId):
        assert use_case.execute(typed_id) == result
    assert specification.invariants == ["1 / 0"]


@pytest.mark.parametrize("method", ["verify_contract", "verify_normal_form"])
def test_missing_identifier_keeps_schema_refusal(method, tmp_path):
    use_case = VerifyPfpContractsUseCase(PfpFileSystemStorageAdapter(tmp_path))
    result = getattr(use_case, method)("missing")
    assert result.is_err
    assert result.unwrap_err().code == RefusalCode.SCHEMA_VIOLATION
    assert "not found" in result.unwrap_err().message


@pytest.mark.parametrize("method", ["verify_all", "verify_all_normal_forms", "verify_normal_form"])
def test_malformed_catalog_keeps_schema_refusal(method, tmp_path):
    (tmp_path / "normal_forms").mkdir()
    (tmp_path / "normal_forms" / "nf.broken.yaml").write_text("identity: [invalid", encoding="utf-8")
    use_case = VerifyPfpContractsUseCase(PfpFileSystemStorageAdapter(tmp_path))
    result = getattr(use_case, method)(*(["nf.broken"] if method == "verify_normal_form" else []))
    assert result.is_err
    assert result.unwrap_err().code == RefusalCode.SCHEMA_VIOLATION

