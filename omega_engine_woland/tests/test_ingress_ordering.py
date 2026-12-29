"""Refusal happens *before* work, not merely instead of a result.

Seed defect 2 of the adversarial campaign: `execute_bout` loaded a profile and
constructed a runtime before `WorkPacketV1` applied the 16 KiB text ceiling. The
limit existed; the ordering did not.

The campaign is explicit that receiving a refusal is not enough on its own --
"spies at each boundary must remain at zero calls". So every test here asserts
on a call counter, not only on the exception. A test that checked only the raise
would still pass if the profile were loaded, the runtime built, and the bomb
hashed on the way to refusing.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, replace

import pytest

from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    IngressRefusal,
)
from omega_engine.moscow.operads.application.woland_instruction_admission import (
    ordered_bodies_digest,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland import runtime as woland_runtime
from omega_engine_woland.domain.estate_ports import AntiSkillDecisionV1
from omega_engine_woland.domain.instruction_ingress import (
    InstructionIngressReceiptV1,
    instruction_request_digest,
)
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.anti_skill_predispatch import (
    bout_dispatch_subject,
    require_pre_dispatch_clear,
)
from omega_engine_woland.use_cases.bout_service import WolandSwarmService

# One byte over, in ASCII and in four-byte code points. The multibyte case is
# 4097 bytes from 1025 characters: a character-counting ceiling admits it.
OVERSIZE_ASCII = "a" * (MAX_ADMITTED_TEXT_BYTES + 1)
OVERSIZE_MULTIBYTE = "\U0001f4a3" * (MAX_ADMITTED_TEXT_BYTES // 4 + 1)
AT_CEILING = "a" * MAX_ADMITTED_TEXT_BYTES


def bound_instruction_receipt(
    request: WolandBoutRequestV1, *, with_plan: bool = True
) -> InstructionIngressReceiptV1:
    """An injected verifier test double, not a production admission issuer."""
    body = "Preserve the exact checker evidence."
    sources = [[
        "omega_engine_operads/catalog/operands/v1/test/checker.md",
        "sha256:" + "a" * 64,
    ]]
    snapshot = (json.dumps(
        {"schema": "oewas.woland.source_snapshot.v0.1", "sources": sources},
        sort_keys=True, separators=(",", ":"), ensure_ascii=True,
    ) + "\n").encode("ascii")
    source_digest = "sha256:" + hashlib.sha256(snapshot).hexdigest()
    payload = {
        "schema_version": "oewas.woland.instruction_plan_transport.v0.1",
        "manifest_digest": "sha256:" + "3" * 64,
        "selection_digest": "sha256:" + "4" * 64,
        "plan_digest": "sha256:" + "1" * 64,
        "source_snapshot_digest": source_digest,
        "ordered_bodies_digest": ordered_bodies_digest((body,)),
        "ordered_operand_bodies": [body],
        "source_digests": sources,
        "operation_ids": ["test.checker"],
        "instruction_bytes": len(body.encode("utf-8")),
        "authority_effect": "None",
    }
    return InstructionIngressReceiptV1(
        request_digest=instruction_request_digest(request),
        plan_digest="sha256:" + "1" * 64,
        source_snapshot_digest=source_digest,
        admission_receipt_id="sha256:" + "3" * 64,
        verifier_id="test.external_instruction_verifier",
        plan_payload=(json.dumps(payload, sort_keys=True, separators=(",", ":"),
                                 ensure_ascii=True).encode("ascii") if with_plan else None),
    )


@dataclass
class Spy:
    """A callable that records that it should never have been called."""

    calls: int = 0

    def execute_bout(self, *args, **kwargs):
        self.calls += 1
        raise AssertionError(
            "this boundary ran on input that should already have been refused"
        )


@dataclass(frozen=True)
class UnvalidatedRequest:
    """A stand-in that skips `WolandBoutRequestV1.__post_init__`.

    The value object refuses an oversize objective at construction, so in
    production `execute_bout` can never see one. That is the stronger fence and
    it is also what would make a service-level test vacuous -- the spies would
    read zero because the call never happened, proving nothing about the
    service.

    This duck type is how the service's own guard is tested for real: it is
    handed exactly what a careless caller or a future construction path could
    hand it, and it must still refuse before touching anything.
    """

    objective: str
    task_key: str = "task_ingress_ordering"
    max_rounds: int = 4
    fixture_mode: bool = True
    request_external_admission: bool = False
    authority_effect: str = "None"
    swarm_type: str = "open-topic"


class TestTheValueObjectRefusesAtConstruction:
    @pytest.mark.parametrize(
        "objective", [OVERSIZE_ASCII, OVERSIZE_MULTIBYTE], ids=["ascii", "multibyte"]
    )
    def test_an_oversize_objective_cannot_be_constructed(self, objective: str) -> None:
        with pytest.raises(IngressRefusal) as caught:
            WolandBoutRequestV1(objective=objective, task_key="task_bomb")
        assert caught.value.receipt.refusal_code == REFUSAL_TEXT_TOO_LARGE

    def test_the_ceiling_is_inclusive(self) -> None:
        request = WolandBoutRequestV1(objective=AT_CEILING, task_key="task_at_ceiling")
        assert request.objective == AT_CEILING

    def test_the_multibyte_case_is_not_merely_long_in_characters(self) -> None:
        """Guards the guard.

        If `OVERSIZE_MULTIBYTE` also exceeded the ceiling in characters, the
        parametrised test above would pass against a character-counting
        implementation and prove nothing.
        """
        assert len(OVERSIZE_MULTIBYTE) < MAX_ADMITTED_TEXT_BYTES
        assert len(OVERSIZE_MULTIBYTE.encode("utf-8")) > MAX_ADMITTED_TEXT_BYTES

    def test_an_oversize_objective_is_refused_before_it_is_normalized(self) -> None:
        """Order inside the value object, not just at its edge.

        A trailing space makes this objective fail the normalization check too.
        The refusal must be the size one, because `.strip()` copies the whole
        string -- doing megabytes of work to produce a different complaint about
        input that was already inadmissible.
        """
        with pytest.raises(IngressRefusal):
            WolandBoutRequestV1(objective=OVERSIZE_ASCII + " ", task_key="task_bomb")

    def test_an_ordinary_bad_objective_still_raises_the_ordinary_error(self) -> None:
        # The new refusal must not swallow the existing validation. An empty
        # objective is a malformed request, not a text bomb.
        with pytest.raises(ValueError, match="normalized nonempty"):
            WolandBoutRequestV1(objective="", task_key="task_empty")
        with pytest.raises(ValueError, match="normalized nonempty"):
            WolandBoutRequestV1(objective=" leading", task_key="task_unnormalized")


class TestTheServiceRefusesBeforeNativeExecution:
    @pytest.mark.parametrize(
        "objective", [OVERSIZE_ASCII, OVERSIZE_MULTIBYTE], ids=["ascii", "multibyte"]
    )
    def test_native_execution_is_not_reached(self, objective: str) -> None:
        native = Spy()
        service = WolandSwarmService(
            native_execution=native, native_support=DefaultNativeOperationPort()
        )

        with pytest.raises(IngressRefusal) as caught:
            service.execute_bout(UnvalidatedRequest(objective=objective))

        assert caught.value.receipt.refusal_code == REFUSAL_TEXT_TOO_LARGE
        assert native.calls == 0, "native execution ran for a refused bout"

    def test_the_spies_would_have_fired_on_an_admissible_objective(self, tmp_path) -> None:
        """The negative control, without which the test above is vacuous.

        If `execute_bout` never reached native execution for *any* input --
        because of a typo in the constructor keyword, say -- the zero-call
        assertions would hold for the wrong reason. Here the same spies are
        given an admissible objective and must be reached.
        """
        native = Spy()
        service = WolandSwarmService(
            repo_root=tmp_path, native_execution=native,
            native_support=DefaultNativeOperationPort(),
        )

        with pytest.raises(AssertionError, match="should already have been refused"):
            service.execute_bout(UnvalidatedRequest(objective="a small objective"))

        assert native.calls == 1

    def test_the_refusal_reflects_none_of_the_payload(self) -> None:
        marker = "CANARY-OBJECTIVE-CONTENT"
        service = WolandSwarmService(
            native_execution=Spy(), native_support=DefaultNativeOperationPort()
        )

        with pytest.raises(IngressRefusal) as caught:
            service.execute_bout(
                UnvalidatedRequest(objective=marker + OVERSIZE_ASCII)
            )

        assert marker not in str(caught.value)
        assert marker not in repr(caught.value.receipt.to_dict())


class TestInstructionIngressPrecedesEveryExecutionPath:
    def test_service_builder_defers_native_openrouter_until_after_ingress(
        self, tmp_path
    ) -> None:
        service = woland_runtime.build_woland_service(
            tmp_path, provider="openrouter",
            learning_completion=object(), intelligence_collection=object(),
        )

        result = service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False,
        ))
        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_UNBOUND"

        class RefusingIngress:
            def pre_dispatch(self, request):
                return Err(Refusal("INSTRUCTION_UNADMITTED", request.task_key, "test"))

        refusing_service = woland_runtime.build_woland_service(
            tmp_path, provider="openrouter", instruction_ingress=RefusingIngress(),
            learning_completion=object(), intelligence_collection=object(),
        )
        refused = refusing_service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False,
        ))
        assert isinstance(refused, Err)
        assert refused.error.code == "INSTRUCTION_UNADMITTED"


    def test_nonfixture_service_request_is_strict_without_an_opt_in(self) -> None:
        native = Spy()
        service = WolandSwarmService(
            native_execution=native,
            native_support=DefaultNativeOperationPort(),
        )

        result = service.execute_bout(UnvalidatedRequest(
            objective="small objective", fixture_mode=False
        ))

        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_UNBOUND"
        assert native.calls == 0

    def test_strict_unbound_refuses_before_the_native_spy(self) -> None:
        native = Spy()
        service = WolandSwarmService(
            native_execution=native,
            require_instruction_ingress=True,
            native_support=DefaultNativeOperationPort(),
        )

        result = service.execute_bout(UnvalidatedRequest(objective="small objective"))

        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_UNBOUND"
        assert native.calls == 0

    def test_strict_unbound_refuses_before_native_execution(self, tmp_path) -> None:
        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution ran before instruction ingress")

        native = NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path,
            native_execution=native,
            require_instruction_ingress=True,
            native_support=DefaultNativeOperationPort(),
        )

        result = service.execute_bout(UnvalidatedRequest(objective="small objective"))

        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_UNBOUND"
        assert native.calls == 0

    def test_refusing_ingress_precedes_native_execution(self, tmp_path) -> None:
        class RefusingIngress:
            calls = 0

            def pre_dispatch(self, request):
                self.calls += 1
                return Err(Refusal("INSTRUCTION_UNADMITTED", request.task_key, "test"))

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution ran after refusal")

        ingress, native = RefusingIngress(), NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path,
            native_execution=native,
            instruction_ingress=ingress,
            require_instruction_ingress=True,
            native_support=DefaultNativeOperationPort(),
        )

        result = service.execute_bout(UnvalidatedRequest(objective="small objective"))

        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_UNADMITTED"
        assert ingress.calls == 1
        assert native.calls == 0

    def test_passing_ingress_reaches_native_boundary(self, tmp_path) -> None:
        class PassingIngress:
            calls = 0

            def pre_dispatch(self, request):
                self.calls += 1
                return Ok(bound_instruction_receipt(request))

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native boundary reached")

        ingress, native = PassingIngress(), NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path,
            native_execution=native,
            instruction_ingress=ingress,
            require_instruction_ingress=True,
            native_support=DefaultNativeOperationPort(),
        )

        with pytest.raises(AssertionError, match="native boundary reached"):
            service.execute_bout(WolandBoutRequestV1(
                objective="small objective", task_key="task_ingress_ordering"
            ))

        assert ingress.calls == native.calls == 1

    def test_bare_ok_cannot_replace_plan_bound_receipt(self, tmp_path) -> None:
        class BareIngress:
            def pre_dispatch(self, request):
                return Ok(None)

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution ran after bare ingress")

        native = NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path, native_execution=native,
            instruction_ingress=BareIngress(),
            native_support=DefaultNativeOperationPort(),
        )
        result = service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False,
        ))
        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_INVALID"
        assert native.calls == 0

    def test_hash_only_receipt_refuses_before_anti_skill_or_native(self, tmp_path) -> None:
        class HashOnlyIngress:
            def pre_dispatch(self, request):
                return Ok(bound_instruction_receipt(request, with_plan=False))

        class AntiSkillSpy:
            calls = 0

            def evaluate(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("anti-skill gate saw a hash-only plan")

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution saw a hash-only plan")

        anti_skill, native = AntiSkillSpy(), NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path, native_execution=native,
            instruction_ingress=HashOnlyIngress(), anti_skill_gate=anti_skill,
            native_support=DefaultNativeOperationPort(),
        )
        result = service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False,
        ))
        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_PLAN_BYTES_UNBOUND"
        assert anti_skill.calls == native.calls == 0

    def test_mutated_plan_payload_refuses_before_native(self, tmp_path) -> None:
        class MutatedIngress:
            def pre_dispatch(self, request):
                receipt = bound_instruction_receipt(request)
                object.__setattr__(receipt, "plan_payload", receipt.plan_payload + b" ")
                return Ok(receipt)

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution saw a mutated plan")

        native = NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path, native_execution=native,
            instruction_ingress=MutatedIngress(),
            native_support=DefaultNativeOperationPort(),
        )
        result = service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False,
        ))
        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_PLAN_PAYLOAD_INVALID"
        assert native.calls == 0


    def test_receipt_for_different_request_cannot_dispatch(self, tmp_path) -> None:
        original = WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False, compute_budget=100,
        )

        class StaleIngress:
            def pre_dispatch(self, request):
                return Ok(bound_instruction_receipt(original))

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution ran after mismatched ingress")

        native = NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path, native_execution=native,
            instruction_ingress=StaleIngress(),
            native_support=DefaultNativeOperationPort(),
        )
        result = service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering",
            fixture_mode=False, compute_budget=101,
        ))
        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_REQUEST_MISMATCH"
        assert native.calls == 0

    def test_ingress_exception_is_a_typed_refusal_without_payload_echo(self) -> None:
        class BrokenIngress:
            def pre_dispatch(self, request):
                raise RuntimeError(request.objective)

        marker = "SECRET-OBJECTIVE-MARKER"
        native = Spy()
        service = WolandSwarmService(
            native_execution=native,
            instruction_ingress=BrokenIngress(),
            require_instruction_ingress=True,
            native_support=DefaultNativeOperationPort(),
        )

        result = service.execute_bout(UnvalidatedRequest(objective=marker))

        assert isinstance(result, Err)
        assert result.error.code == "INSTRUCTION_INGRESS_FAILED"
        assert marker not in str(result.error)
        assert native.calls == 0

    def test_admitted_nonfixture_request_still_needs_anti_skill_gate(self, tmp_path) -> None:
        class PassingIngress:
            def pre_dispatch(self, request):
                return Ok(bound_instruction_receipt(request))

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                raise AssertionError("native execution ran without anti-skill clearance")

        native = NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path,
            native_execution=native,
            instruction_ingress=PassingIngress(),
            native_support=DefaultNativeOperationPort(),
        )

        result = service.execute_bout(WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering", fixture_mode=False
        ))

        assert isinstance(result, Err)
        assert result.error.code == "ANTI_SKILL_PRE_DISPATCH_UNBOUND"
        assert native.calls == 0

    def test_both_predispatch_gates_reach_native_boundary(self, tmp_path) -> None:
        request = WolandBoutRequestV1(
            objective="small objective", task_key="task_ingress_ordering", fixture_mode=False
        )
        expected_receipt = bound_instruction_receipt(request)

        class PassingIngress:
            def pre_dispatch(self, request):
                return Ok(expected_receipt)

        class ClearAntiSkill:
            calls = 0

            def evaluate(self, stage, subject):
                self.calls += 1
                assert subject["evidence_scope"] == [
                    f"task:{request.task_key}",
                    f"request:{expected_receipt.request_digest}",
                    f"plan:{expected_receipt.plan_digest}",
                    f"source:{expected_receipt.source_snapshot_digest}",
                    f"manifest:{expected_receipt.admission_receipt_id}",
                ]
                assert subject["approval_reference"] == ""
                return Ok(AntiSkillDecisionV1(
                    stage=stage,
                    subject_id=subject["subject_id"],
                    disposition="CLEAR",
                    registry_id="sha256:" + "1" * 64,
                    activation_profile_digest="sha256:" + "2" * 64,
                    hit_ids=(),
                    receipt_id="sha256:" + "3" * 64,
                ))

        class NativeSpy:
            calls = 0

            def execute_bout(self, *args, **kwargs):
                self.calls += 1
                assert kwargs["instruction_plan"]["ordered_operand_bodies"] == [
                    "Preserve the exact checker evidence."
                ]
                raise AssertionError("native boundary reached")

        anti_skill, native = ClearAntiSkill(), NativeSpy()
        service = WolandSwarmService(
            repo_root=tmp_path,
            native_execution=native,
            instruction_ingress=PassingIngress(),
            anti_skill_gate=anti_skill,
            native_support=DefaultNativeOperationPort(),
        )

        with pytest.raises(AssertionError, match="native boundary reached"):
            service.execute_bout(request)

        assert anti_skill.calls == native.calls == 1


def test_predispatch_subject_changes_with_plan_source_and_approval() -> None:
    request = WolandBoutRequestV1(
        objective="small objective", task_key="task_ingress_ordering", fixture_mode=False
    )
    receipt = bound_instruction_receipt(request)
    base = bout_dispatch_subject("woland.test", request, receipt).subject_id
    for field in ("plan_digest", "source_snapshot_digest", "admission_receipt_id"):
        other = replace(receipt, plan_payload=None, **{field: "sha256:" + "f" * 64})
        assert bout_dispatch_subject("woland.test", request, other).subject_id != base


def test_stale_plan_receipt_refuses_before_anti_skill_gate() -> None:
    request = WolandBoutRequestV1("small objective", "task_ingress_ordering")
    changed = WolandBoutRequestV1("different objective", "task_ingress_ordering")
    receipt = bound_instruction_receipt(changed)

    class GateSpy:
        calls = 0

        def evaluate(self, *args, **kwargs):
            self.calls += 1
            raise AssertionError("stale plan reached anti-skill gate")

    gate = GateSpy()
    result = require_pre_dispatch_clear(gate, "woland.test", request, receipt)
    assert result.is_err
    assert result.unwrap_err().code == "ANTI_SKILL_PLAN_BINDING_INVALID"
    assert gate.calls == 0
