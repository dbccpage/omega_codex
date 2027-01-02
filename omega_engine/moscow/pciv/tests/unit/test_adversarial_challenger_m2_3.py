"""Empirical adversarial test harness for PromptWorkbenchController (Milestone 2 Iteration 2).

Challenger: challenger_m2_3
Roles: critic, specialist
Verification scope:
- PromptWorkbenchController across all 7 operations:
  * prepare: keyword permutations (seed, mode, family, apply_ops, parent_run, parent, nonce, run_id, now, mode_granted, mode_reason), missing seed error
  * choose_family: string choices, dict choices, invalid choices, text boundaries
  * check: keyword checks (reply, raw_reply, served_by, requested_model, fixture, origin, check_request)
  * ops_catalogue: catalogue inspection
  * apply_healthy: unknown ops, empty seed, custom known/operads
  * package: roundtrip and invalid run handling
  * receipt: roundtrip and invalid run handling
- Direct FFI flat payload: invoke host.invoke_runtime('prompt_workbench', ...) to stress Rust fallback robustness.
"""

from __future__ import annotations

from typing import Any

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_prompt_civilization.controllers.workbench_controller import (
    PromptWorkbenchController,
)

SUPPLIER_SEED = (
    "Recommend the best supplier for 100 laptops. A costs $900 each and can deliver in 20 days. "
    "B costs $970 each and can deliver in 10 days. The budget is $100,000 and we need them in 14 days. "
    "Keep the answer short and don't make up missing details."
)


@pytest.fixture
def controller() -> PromptWorkbenchController:
    return PromptWorkbenchController()


@pytest.fixture
def host() -> RustSymbolGameHost:
    return RustSymbolGameHost()


# ==============================================================================
# 1. OPERATION: ops_catalogue
# ==============================================================================
class TestOpsCatalogue:
    def test_ops_catalogue_structure(self, controller: PromptWorkbenchController):
        cat = controller.ops_catalogue()
        assert isinstance(cat, dict)
        assert "catalog_version" in cat
        assert "operations" in cat
        assert isinstance(cat["operations"], list)
        assert len(cat["operations"]) > 0
        first_op = cat["operations"][0]
        assert "id" in first_op
        assert "name" in first_op


# ==============================================================================
# 2. OPERATION: prepare (Keyword Permutations & Boundary Conditions)
# ==============================================================================
class TestPrepareKeywordsAndBoundaries:
    def test_prepare_seed_only(self, controller: PromptWorkbenchController):
        run = controller.prepare(seed="Analyze quantum state tomographies.")
        assert run["schema_version"] == "omega.pfp.workbench-run.v1"
        assert run["seed_text"] == "Analyze quantum state tomographies."
        assert run["mode_granted"] == "offline"
        assert "run_id" in run
        assert "nonce" in run

    @pytest.mark.parametrize("valid_mode", ["offline", "live"])
    def test_prepare_seed_and_valid_modes(
        self, controller: PromptWorkbenchController, valid_mode: str
    ):
        run = controller.prepare(seed="Test prompt for mode validation.", mode=valid_mode)
        assert run["mode_granted"] == valid_mode

    @pytest.mark.parametrize("invalid_mode", ["byok", "sponsor_free", "work_anthropic", "totally_invalid_mode_name"])
    def test_prepare_invalid_mode_refuses(
        self, controller: PromptWorkbenchController, invalid_mode: str
    ):
        with pytest.raises(ValueError, match="REQUEST_INVALID|unknown variant"):
            controller.prepare(seed="Valid seed text", mode=invalid_mode)

    def test_prepare_family_string_generic(self, controller: PromptWorkbenchController):
        run = controller.prepare(seed="Write clean documentation.", family="generic.v1")
        assert run["family"]["id"] == "generic.v1"

    def test_prepare_family_string_auto(self, controller: PromptWorkbenchController):
        run = controller.prepare(seed="Write clean documentation.", family="auto")
        assert run["family"]["id"] in ("generic.v1", "procurement_compare.v1")

    @pytest.mark.parametrize(
        "dict_family",
        [
            {"id": "generic.v1"},
            {"choice": "generic.v1"},
            {"family": "generic.v1"},
            {"other_key": "ignored_falls_back_to_auto"},
        ],
    )
    def test_prepare_family_dict_permutations(
        self, controller: PromptWorkbenchController, dict_family: dict[str, Any]
    ):
        run = controller.prepare(seed="Formal mathematics prompt.", family=dict_family)
        assert run["family"]["id"] == "generic.v1"

    def test_prepare_apply_ops_keyword(self, controller: PromptWorkbenchController):
        run = controller.prepare(
            seed="Analyze tensor networks.",
            apply_ops=[],
        )
        assert isinstance(run.get("applied_healthy"), list)

    def test_prepare_parent_run_without_parent_refuses(
        self, controller: PromptWorkbenchController
    ):
        parent_id = "0123456789abcdef0123456789abcdef"
        with pytest.raises(ValueError, match="PARENT_MISMATCH"):
            controller.prepare(
                seed="Derived child prompt text.",
                parent_run=parent_id,
            )

    def test_prepare_parent_run_with_matching_parent_succeeds(
        self, controller: PromptWorkbenchController
    ):
        parent_id = "0123456789abcdef0123456789abcdef"
        parent_dict = {
            "run_id": parent_id,
            "node_id": "0123456789abcdef0123456789abcdef",
            "seed_sha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        }
        run = controller.prepare(
            seed="Derived child prompt text with matching parent.",
            parent_run=parent_id,
            parent=parent_dict,
        )
        assert run["lineage"][0]["parent_id"] == parent_id

    def test_prepare_envelope_keywords(self, controller: PromptWorkbenchController):
        custom_nonce = "0123456789abcdef0123456789abcdef"
        custom_run_id = "fedcba9876543210fedcba9876543210"
        custom_now = "2026-11-08T12:00:00Z"
        custom_reason = "authorized by automated tester"
        parent_id = "0123456789abcdef0123456789abcdef"
        parent_dict = {
            "run_id": parent_id,
            "node_id": "0123456789abcdef0123456789abcdef",
            "seed_sha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        }

        run = controller.prepare(
            seed="Seed text with complete explicit envelope.",
            mode="offline",
            family="generic.v1",
            parent_run=parent_id,
            nonce=custom_nonce,
            run_id=custom_run_id,
            now=custom_now,
            mode_granted="offline",
            mode_reason=custom_reason,
            parent=parent_dict,
        )
        assert run["nonce"] == custom_nonce
        assert run["run_id"] == custom_run_id
        assert run["prepared_at"] == custom_now
        assert run["mode_reason"] == custom_reason
        assert run["lineage"][0]["parent_id"] == parent_id

    def test_prepare_invalid_run_id_refuses(self, controller: PromptWorkbenchController):
        with pytest.raises(ValueError, match="RUN_ID_INVALID"):
            controller.prepare(
                seed="Seed with invalid run id",
                run_id="invalid_non_hex_run_id_name",
            )

    def test_prepare_missing_seed_refuses(self, controller: PromptWorkbenchController):
        # Empty prepare call
        with pytest.raises(ValueError, match="REQUEST_INVALID|missing field `seed`"):
            controller.prepare()

        # Seed=None
        with pytest.raises(ValueError, match="REQUEST_INVALID|missing field `seed`"):
            controller.prepare(seed=None)

        # Mode without seed
        with pytest.raises(ValueError, match="REQUEST_INVALID|missing field `seed`"):
            controller.prepare(mode="offline")

        # Empty request mapping
        with pytest.raises(ValueError, match="REQUEST_INVALID|missing field `seed`"):
            controller.prepare(request={})

    def test_prepare_extra_kwargs_passthrough(self, controller: PromptWorkbenchController):
        # Passing seed through extra kwargs when seed kwarg is None
        run = controller.prepare(extra_seed="ignored", seed="Seed from explicit kwarg")
        assert run["seed_text"] == "Seed from explicit kwarg"


# ==============================================================================
# 3. OPERATION: choose_family
# ==============================================================================
class TestChooseFamily:
    def test_choose_family_string_generic(self, controller: PromptWorkbenchController):
        res = controller.choose_family("Prove correctness of sorting.", choice="generic.v1")
        assert res["id"] == "generic.v1"
        assert res["forced"] is True

    def test_choose_family_string_auto(self, controller: PromptWorkbenchController):
        res = controller.choose_family("Prove correctness of sorting.", choice="auto")
        assert res["id"] == "generic.v1"
        assert res["forced"] is False

    def test_choose_family_procurement_applicable(self, controller: PromptWorkbenchController):
        # Text with valid procurement structure
        res = controller.choose_family(SUPPLIER_SEED, choice="procurement_compare.v1")
        assert res["id"] in ("generic.v1", "procurement_compare.v1")

    def test_choose_family_procurement_not_applicable_refuses(
        self, controller: PromptWorkbenchController
    ):
        # Non-procurement text forced to procurement_compare.v1 should refuse with typed refusal
        with pytest.raises(ValueError, match="FAMILY_NOT_APPLICABLE"):
            controller.choose_family("Short text with no numbers or suppliers.", choice="procurement_compare.v1")

    @pytest.mark.parametrize(
        "dict_choice, expected_forced",
        [
            ({"id": "generic.v1"}, True),
            ({"choice": "generic.v1"}, True),
            ({"family": "generic.v1"}, True),
            ({"unrelated_key": "some_value"}, False),
        ],
    )
    def test_choose_family_dict_choices(
        self,
        controller: PromptWorkbenchController,
        dict_choice: dict[str, Any],
        expected_forced: bool,
    ):
        res = controller.choose_family("Arbitrary prompt text", choice=dict_choice)
        assert res["id"] == "generic.v1"
        assert res["forced"] is expected_forced

    def test_choose_family_invalid_choice_string_falls_back_gracefully(
        self, controller: PromptWorkbenchController
    ):
        # Invalid string choice should not crash; it deserializes to default Auto
        res = controller.choose_family("Arbitrary prompt text", choice="nonexistent_family_choice")
        assert res["id"] == "generic.v1"
        assert res["forced"] is False

    def test_choose_family_text_boundaries(self, controller: PromptWorkbenchController):
        # Empty text
        r_empty = controller.choose_family("")
        assert r_empty["id"] == "generic.v1"

        # Whitespace text
        r_ws = controller.choose_family("   \n\t  ")
        assert r_ws["id"] == "generic.v1"

        # 50KB text
        huge_text = "Prompt text for categorization: " + ("token " * 10000)
        r_huge = controller.choose_family(huge_text)
        assert r_huge["id"] == "generic.v1"


# ==============================================================================
# 4. OPERATION: check
# ==============================================================================
class TestCheckKeywords:
    @pytest.fixture
    def prepared_run(self, controller: PromptWorkbenchController) -> dict[str, Any]:
        return controller.prepare(seed="Check operation test prompt.", mode="offline")

    def test_check_raw_reply(
        self, controller: PromptWorkbenchController, prepared_run: dict[str, Any]
    ):
        report = controller.check(prepared_run, raw_reply="Standard reply content.")
        assert isinstance(report, dict)
        assert "checks" in report or "checks_ran" in report or "verdict" in report

    def test_check_reply_kwarg(
        self, controller: PromptWorkbenchController, prepared_run: dict[str, Any]
    ):
        report = controller.check(prepared_run, reply="Reply passed via reply keyword.")
        assert isinstance(report, dict)
        assert "checks" in report or "checks_ran" in report or "verdict" in report

    def test_check_metadata_kwargs(
        self, controller: PromptWorkbenchController, prepared_run: dict[str, Any]
    ):
        report = controller.check(
            prepared_run,
            reply="Reply with explicit service metadata.",
            served_by="tester-host-01",
            requested_model="claude-3-5-sonnet",
            origin={"lane": "offline", "channel": "empirical_challenge"},
        )
        assert isinstance(report, dict)
        assert report.get("served_by") == "tester-host-01" or "checks" in report

    def test_check_explicit_check_request(
        self, controller: PromptWorkbenchController, prepared_run: dict[str, Any]
    ):
        report = controller.check(
            prepared_run,
            check_request={"raw_reply": "Reply via check_request dict."},
        )
        assert isinstance(report, dict)

    def test_check_invalid_run_raises(self, controller: PromptWorkbenchController):
        with pytest.raises(ValueError, match="RUN_INVALID"):
            controller.check(run={})

        with pytest.raises(ValueError, match="RUN_INVALID"):
            controller.check(run={"bad_schema": 12345})


# ==============================================================================
# 5. OPERATIONS: package & receipt
# ==============================================================================
class TestPackageAndReceipt:
    def test_package_and_receipt_roundtrip(self, controller: PromptWorkbenchController):
        run = controller.prepare(seed="Package and receipt end-to-end prompt.", mode="offline")
        check_rep = controller.check(run, reply="Checked response.")
        assert check_rep is not None

        # Package
        pkg = controller.package(run)
        assert pkg["status"] == "PACKAGED"
        assert "zip_base64" in pkg
        assert "manifest" in pkg

        # Receipt
        rcpt = controller.receipt(run)
        assert rcpt["schema_version"] == "omega.pfp.workbench-run.v1"
        assert rcpt["run_id"] == run["run_id"]

    def test_package_invalid_run_raises(self, controller: PromptWorkbenchController):
        with pytest.raises(ValueError, match="RUN_INVALID"):
            controller.package(run={})

    def test_receipt_invalid_run_raises(self, controller: PromptWorkbenchController):
        with pytest.raises(ValueError, match="RUN_INVALID"):
            controller.receipt(run={})


# ==============================================================================
# 6. OPERATION: apply_healthy
# ==============================================================================
class TestApplyHealthy:
    def test_apply_healthy_unknown_op_refuses(self, controller: PromptWorkbenchController):
        with pytest.raises(ValueError, match="OP_UNKNOWN"):
            controller.apply_healthy(
                seed="Clean prompt candidate text.",
                op_ids=["TOTALLY_UNKNOWN_OP_ID"],
            )

    def test_apply_healthy_empty_seed_refuses(self, controller: PromptWorkbenchController):
        with pytest.raises(ValueError, match="OP_NOT_APPLICABLE"):
            controller.apply_healthy(seed="")


# ==============================================================================
# 7. DIRECT FFI FLAT PAYLOAD (Rust fallback defense-in-depth)
# ==============================================================================
class TestDirectFfiFlatPayload:
    def test_direct_ffi_prepare_flat_payload(self, host: RustSymbolGameHost):
        """Invoke runtime with flat payload without 'request' key to test port_host fallback."""
        payload = {
            "operation": "prepare",
            "seed": "Direct FFI flat payload without request envelope.",
            "mode": "offline",
        }
        res = host.invoke_runtime("prompt_workbench", payload)
        assert res.is_ok
        val = res.value
        assert val["success"] is True
        assert val["result"]["refusal"] is None
        outcome = val["result"]["outcome"]
        assert outcome["schema_version"] == "omega.pfp.workbench-run.v1"
        assert outcome["seed_text"] == "Direct FFI flat payload without request envelope."
        assert outcome["mode_granted"] == "offline"

    def test_direct_ffi_prepare_flat_with_envelope(self, host: RustSymbolGameHost):
        """Invoke runtime with flat payload including envelope parameters."""
        nonce = "aabbccddeeff00112233445566778899"
        payload = {
            "operation": "prepare",
            "seed": "Direct FFI flat payload with explicit envelope.",
            "mode": "offline",
            "family": "generic.v1",
            "nonce": nonce,
            "mode_reason": "direct FFI validation test",
        }
        res = host.invoke_runtime("prompt_workbench", payload)
        assert res.is_ok
        outcome = res.value["result"]["outcome"]
        assert outcome["nonce"] == nonce
        assert outcome["family"]["id"] == "generic.v1"
        assert outcome["mode_reason"] == "direct FFI validation test"

    def test_direct_ffi_prepare_missing_seed_refuses(self, host: RustSymbolGameHost):
        """Invoke direct FFI prepare with no seed to verify typed Rust refusal."""
        payload = {
            "operation": "prepare",
            "mode": "offline",
        }
        res = host.invoke_runtime("prompt_workbench", payload)
        assert res.is_ok
        val = res.value
        assert val["success"] is True
        refusal = val["result"]["refusal"]
        assert refusal is not None
        assert refusal["code"] == "REQUEST_INVALID"
        assert "missing field `seed`" in refusal["message"]

    def test_direct_ffi_unknown_operation_refuses(self, host: RustSymbolGameHost):
        payload = {"operation": "completely_unknown_operation_9999"}
        res = host.invoke_runtime("prompt_workbench", payload)
        assert res.is_ok
        refusal = res.value["result"]["refusal"]
        assert refusal is not None
        assert refusal["code"] == "UNKNOWN_WORKBENCH_OPERATION"

    def test_direct_ffi_choose_family_with_seed_key(self, host: RustSymbolGameHost):
        """Verify choose_family accepts 'seed' key when 'text' key is absent."""
        payload = {
            "operation": "choose_family",
            "seed": "Candidate text passed via seed key.",
            "choice": "generic.v1",
        }
        res = host.invoke_runtime("prompt_workbench", payload)
        assert res.is_ok
        outcome = res.value["result"]["outcome"]
        assert outcome["id"] == "generic.v1"
        assert outcome["forced"] is True
