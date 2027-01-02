"""Builds the focused native action host; no mocks in the successful path."""

import copy
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from omega_engine_applications.wdp_products.kernel.adapter import WdpReceiptIssuer
from omega_engine_applications.wdp_products.kernel.contracts import ReceiptRecord, TypedRefusal
from omega_engine_applications.wdp_products.p4_observation_budget.action_native import (
    NativeActionHost,
)
from omega_engine_cognitive_operations.infrastructure.wdp_observation_budget_adapter import (
    WdpObservationBudgetAdapter,
)
from omega_engine_cognitive_operations.use_cases.observation_budget_planner import (
    ActionObservationRequest,
    ObservationBudgetRequest,
    plan_observation_budget,
)


def fixture():
    return {
        "schema": "institution-witness-decision/v2",
        "states": ["m1", "m2", "m3"],
        "permitted_actions": {"m1": ["a", "b"], "m2": ["b", "c"], "m3": ["a", "c"]},
        "instruments": {
            "t1": {"cost": 1, "outcomes": {"m1": "0", "m2": "1", "m3": "1"}},
            "t2": {"cost": 10, "outcomes": {"m1": "0", "m2": "0", "m3": "1"}},
        },
        "observation_budget": 1,
        "compute_limit": 1000,
        "context": {"fixture": "synthetic-review-board/v1", "policy": "no-action-authority"},
    }


class NativeActions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[2]
        manifest = root / "omega_engine/crates_rs/omega_wdp_action_host/Cargo.toml"
        target = Path(tempfile.gettempdir()) / "omega-wdp-action-host-tests-v1"
        environment = dict(os.environ)
        environment.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
        # Build only the focused host, including on clean CI checkouts. Build
        # failure is a test error; no skipped native checks or solver fallback.
        subprocess.run(
            [
                "cargo",
                "build",
                "--locked",
                "--manifest-path",
                str(manifest),
                "--target-dir",
                str(target),
            ],
            cwd=root,
            env=environment,
            check=True,
            timeout=180,
        )
        binary = (
            target
            / "debug"
            / ("omega_wdp_action_host.exe" if os.name == "nt" else "omega_wdp_action_host")
        )
        environment = patch.dict(os.environ, {"OMEGA_WDP_ACTION_HOST": str(binary)})
        cls.addClassCleanup(environment.stop)
        environment.start()

    def call(self, r):
        out = plan_observation_budget(ActionObservationRequest(r), WdpObservationBudgetAdapter())
        self.assertTrue(out.is_ok(), str(out))
        return out.unwrap()

    def test_real_caller_and_receipt(self):
        r = fixture()
        out = self.call(r)
        self.assertEqual(out["certificate"]["rows"][-1]["value"], 1)
        self.assertEqual(out["check"]["claim"], "WIN_OPTIMAL")
        self.assertEqual(out["authority_effect"], "None")
        self.assertTrue(
            WdpReceiptIssuer().verify(ReceiptRecord(**out["receipt"]), r, out["certificate"])
        )

    def test_identity_is_eleven(self):
        r = fixture()
        r["permitted_actions"] = {s: [s] for s in r["states"]}
        r["observation_budget"] = 11
        self.assertEqual(self.call(r)["certificate"]["rows"][-1]["value"], 11)

    def test_zero_impossible_and_budget(self):
        r = fixture()
        r["observation_budget"] = 0
        self.assertEqual(self.call(r)["certificate"]["status"], "unresolved_budget")
        r["instruments"] = {}
        self.assertEqual(self.call(r)["certificate"]["status"], "impossible_witness_family")
        for actions in r["permitted_actions"].values():
            actions.append("common")
        self.assertEqual(self.call(r)["certificate"]["rows"][-1]["value"], 0)

    def test_refusals(self):
        for key, value in [
            ("compute_limit", 0),
            ("states", []),
            ("schema", "wrong"),
            ("observation_budget", True),
        ]:
            r = fixture()
            r[key] = value
            result = plan_observation_budget(
                ActionObservationRequest(r), WdpObservationBudgetAdapter()
            )
            self.assertTrue(result.is_err(), str(result))

    def test_certificate_tampering_and_changed_context(self):
        r = fixture()
        out = self.call(r)
        bad = copy.deepcopy(out["certificate"])
        bad["rows"][-1]["value"] = 0
        self.assertIsInstance(NativeActionHost().check(r, bad), TypedRefusal)
        r["context"]["fixture"] = "changed"
        self.assertIsInstance(NativeActionHost().check(r, out["certificate"]), TypedRefusal)

    def test_missing_native_and_stale_native(self):
        self.assertIsInstance(
            NativeActionHost(binary="nonexistent-native-binary").plan_and_verify(fixture()),
            TypedRefusal,
        )
        with patch.object(Path, "read_bytes", return_value=b"source changed"):
            out = NativeActionHost().plan_and_verify(fixture())
            self.assertEqual(out.code, "native_source_mismatch")

    def test_small_closed_form_grid(self):
        # Two-state independent oracle: common action costs zero; otherwise min separating test.
        for left in ([], ["x"], ["y"], ["x", "y"]):
            for right in ([], ["x"], ["y"], ["x", "y"]):
                r = fixture()
                r["states"] = ["m1", "m2"]
                r["permitted_actions"] = {"m1": left, "m2": right}
                r["instruments"] = {"t": {"cost": 3, "outcomes": {"m1": "0", "m2": "1"}}}
                r["observation_budget"] = 3
                expected = 0 if set(left) & set(right) else 3 if left and right else None
                self.assertEqual(self.call(r)["certificate"]["rows"][-1]["value"], expected)

    def test_loss_metadata_tracks_available_refinement(self):
        r = fixture()
        r["permitted_actions"]["m1"] = []
        self.assertFalse(self.call(r)["check"]["initial_stalled"])
        r["instruments"] = {}
        self.assertTrue(self.call(r)["check"]["initial_stalled"])

    def test_invalid_caller_inputs_return_refusals(self):
        for r in (ActionObservationRequest(None), ObservationBudgetRequest({}, {}, ())):
            self.assertTrue(plan_observation_budget(r, WdpObservationBudgetAdapter()).is_err())
        self.assertTrue(
            WdpObservationBudgetAdapter().plan_and_verify(ActionObservationRequest(None)).is_err()
        )

    def test_malformed_native_replies_return_refusals(self):
        for wire in ("[]", "null", '{"accepted":true,"accepted":false}', '{"x":NaN}', "not-json"):
            with patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, wire, "")):
                reply = NativeActionHost().invoke("solve", fixture())
                self.assertEqual(reply.code, "native_protocol_error")

    def test_check_reply_must_bind_input_and_certificate(self):
        r = fixture()
        c = self.call(r)["certificate"]
        with patch.object(
            NativeActionHost,
            "invoke",
            return_value={"accepted": True, "authority_effect": "None", "initial_stalled": False},
        ):
            self.assertIsInstance(NativeActionHost().check(r, c), TypedRefusal)

    def test_raw_host_rejects_duplicate_nested_keys(self):
        host = NativeActionHost()
        wire = json.dumps({"action": "solve", "request": fixture(), "certificate": None})
        wire = wire.replace('"context": {', '"context": {"fixture":"duplicate",')
        run = subprocess.run([str(host.binary)], input=wire, text=True, capture_output=True)
        self.assertEqual(run.returncode, 2)
        self.assertIn("duplicate map key", run.stdout)


if __name__ == "__main__":
    unittest.main()
