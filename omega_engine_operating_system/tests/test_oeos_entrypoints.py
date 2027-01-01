"""Canonical CLI/API behavior and Operations control-plane removal."""

from __future__ import annotations

import ast
import json
from io import StringIO
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    ExecutionDispositionV1,
    ExecutionResultV1,
    TaskService,
    VerificationResultV1,
)
from omega_engine_operating_system.domain import (
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    TaskStateV1,
)
from omega_engine_operating_system.entrypoints.api import create_app
from omega_engine_operating_system.entrypoints.cli import main
from omega_engine_operating_system.infrastructure import SqliteTaskStore

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)
DIGEST_C = "sha256:" + ("c" * 64)
AUTH_TOKEN = "t" * 64


class Executor:
    def __init__(self, disposition=ExecutionDispositionV1.SUCCEEDED) -> None:
        self.disposition = disposition
        self.calls = 0

    def execute(self, task, cancellation):
        self.calls += 1
        return ExecutionResultV1(
            self.disposition,
            DIGEST_A,
            DIGEST_B,
            (DIGEST_C,),
        )

    def diagnostic(self):
        return {"fixture_only": True, "status": "HEALTHY"}


def kernel(store, disposition=ExecutionDispositionV1.SUCCEEDED):
    executor = Executor(disposition)
    service = TaskService(
        store=store,
        queue=BoundedTaskQueue(4),
        executor=executor,
        verifier=FixedFixtureVerifier(
            VerificationResultV1(
                True,
                "fixture-verifier",
                DIGEST_B,
                DIGEST_C,
            )
        ),
        capabilities=StaticFixtureCapabilities(
            CapabilitySnapshotV1("snapshot-001", "2026-09-08T08:00:00.000000Z", ())
        ),
        checkout_lease=FixtureCheckoutLease(),
        chain_verifier=NativeEventChainVerifier(),
        clock=lambda: "2026-09-08T08:00:00.000000Z",
    )
    return service, executor


def submission(task_id="task-001", key="idem-001"):
    return {
        "action_limits": {
            "max_cost_microunits": 0,
            "max_steps": 20,
            "max_wall_seconds": 600,
            "mutating": False,
        },
        "encrypted_request_ref": EncryptedArtifactRefV1(
            DIGEST_A,
            DIGEST_C,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
        ).to_canonical(),
        "idempotency_key": key,
        "policy_digest": DIGEST_B,
        "repository": "dbccpage/anomalonpy",
        "repository_head_sha": "1" * 40,
        "requested_skills": ["techne-github"],
        "task_family": "code.review",
        "task_id": task_id,
    }


def encrypted_input_reference():
    return EncryptedArtifactRefV1(
        DIGEST_C,
        DIGEST_A,
        "omega.oeos.operator-input.v1",
        "fixture-protector.v1",
        7,
    ).to_canonical()


def client(app, **kwargs):
    headers = {"authorization": f"Bearer {AUTH_TOKEN}"}
    headers.update(kwargs.pop("headers", {}))
    return TestClient(
        app,
        base_url="http://localhost",
        client=("127.0.0.1", 49152),
        raise_server_exceptions=False,
        headers=headers,
        **kwargs,
    )


def test_api_exposes_exact_governed_surface_and_no_legacy_control_plane() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store)
        app = create_app(service, bearer_token=AUTH_TOKEN)
        actual = {
            (method, route.path)
            for route in app.routes
            for method in (route.methods or ())
            if route.path.startswith("/v1/")
        }
        assert actual == {
            ("POST", "/v1/tasks"),
            ("GET", "/v1/tasks/{task_id}"),
            ("GET", "/v1/tasks/{task_id}/events"),
            ("POST", "/v1/tasks/{task_id}/input"),
            ("POST", "/v1/tasks/{task_id}/cancel"),
            ("POST", "/v1/tasks/{task_id}/outcome"),
            ("GET", "/v1/capabilities"),
            ("GET", "/v1/doctor"),
        }
        with client(app) as http:
            assert http.get("/").status_code == 404
            assert http.get("/docs").status_code == 404
            assert http.get("/openapi.json").status_code == 404
            assert http.post("/api/v1/bout/run", json={}).status_code == 404
            assert http.post("/api/v1/sbe/analyze", json={}).status_code == 404


def test_api_submission_status_sse_cancel_outcome_capabilities_and_doctor() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            submitted = http.post("/v1/tasks", json=submission())
            assert submitted.status_code == 202
            assert submitted.json()["state"] == "QUEUED"
            status = http.get("/v1/tasks/task-001")
            assert status.json() == submitted.json()

            events = http.get("/v1/tasks/task-001/events")
            assert events.status_code == 200
            assert events.headers["content-type"].startswith("text/event-stream")
            blocks = [block for block in events.text.split("\n\n") if block]
            assert len(blocks) == 2
            assert "event: harness_event" in blocks[0]
            assert '"to_state":"QUEUED"' in blocks[1]

            cancelled = http.post("/v1/tasks/task-001/cancel")
            assert cancelled.status_code == 202
            assert cancelled.json()["state"] == "CANCELLED"
            outcome = http.post(
                "/v1/tasks/task-001/outcome",
                json={"outcome_code": "HUMAN_REVIEWED", "evidence_digest": DIGEST_C},
            )
            assert outcome.status_code == 202
            assert outcome.json()["state"] == "CANCELLED"
            assert executor.calls == 0

            capability = http.get("/v1/capabilities").json()
            assert capability["schema"] == "omega.oeos.capability-snapshot.v1"
            doctor = http.get("/v1/doctor").json()
            assert doctor["status"] == "HEALTHY"
            assert doctor["authority_effect"] == "None"


def test_api_input_requeues_a_task_that_explicitly_needs_input() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store, ExecutionDispositionV1.NEEDS_INPUT)
        service.submit(
            __import__(
                "omega_engine_operating_system.entrypoints.api",
                fromlist=["TaskSubmitRequest"],
            )
            .TaskSubmitRequest(**submission())
            .to_domain()
        )
        waiting = service.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            rebound = http.post(
                "/v1/tasks/task-001/input",
                json={"encrypted_input_ref": encrypted_input_reference()},
            )
        assert rebound.status_code == 202
        assert rebound.json()["state"] == "QUEUED"

        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            malformed = http.post(
                "/v1/tasks/task-001/input", json={"encrypted_input_ref": DIGEST_C}
            )
        assert malformed.status_code == 422


def test_http_boundary_refuses_remote_origin_oversize_and_duplicate_json() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        app = create_app(service, bearer_token=AUTH_TOKEN)
        with client(app) as http:
            cross_origin = http.post(
                "/v1/tasks",
                json=submission(),
                headers={"origin": "https://example.invalid"},
            )
            assert cross_origin.status_code == 403
            assert cross_origin.json()["refusal_code"] == "LOCAL_OPERATOR_REQUIRED"

            wrong_host = http.get("/v1/doctor", headers={"host": "example.invalid"})
            forwarded = http.get("/v1/doctor", headers={"x-forwarded-for": "127.0.0.1"})
            assert wrong_host.status_code == 403
            assert forwarded.status_code == 403

            oversize = http.post(
                "/v1/tasks",
                content=b"x" * 65537,
                headers={"content-type": "application/json"},
            )
            assert oversize.status_code == 413
            assert oversize.json()["refusal_code"] == "SWARM_REQUEST_TOO_LARGE"

            encoded = http.post(
                "/v1/tasks",
                content=b"not decompressed",
                headers={
                    "content-encoding": "gzip",
                    "content-type": "application/json",
                },
            )
            assert encoded.status_code == 415

            body = json.dumps(submission(), separators=(",", ":"))
            duplicate = body.replace(
                '"task_id":"task-001"',
                '"task_id":"task-001","task_id":"task-forged"',
            )
            refused = http.post(
                "/v1/tasks",
                content=duplicate.encode(),
                headers={"content-type": "application/json"},
            )
            assert refused.status_code == 400
            assert refused.json()["refusal_code"] == "SWARM_JSON_DUPLICATE_KEY"
            assert executor.calls == 0

        with TestClient(
            app,
            base_url="http://localhost",
            client=("192.0.2.1", 49152),
            raise_server_exceptions=False,
            headers={"authorization": f"Bearer {AUTH_TOKEN}"},
        ) as remote:
            response = remote.get("/v1/doctor")
            assert response.status_code == 403
            assert response.json()["refusal_code"] == "LOCAL_OPERATOR_REQUIRED"


def test_http_authentication_precedes_body_read_validation_and_dispatch() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        app = create_app(service, bearer_token=AUTH_TOKEN)
        with TestClient(
            app,
            base_url="http://localhost",
            client=("127.0.0.1", 49152),
            raise_server_exceptions=False,
        ) as unauthenticated:
            missing = unauthenticated.post(
                "/v1/tasks",
                content=b"x" * 65537,
                headers={"content-type": "application/json"},
            )
            wrong = unauthenticated.get(
                "/v1/doctor", headers={"authorization": "Bearer " + ("w" * 64)}
            )
            duplicate = unauthenticated.get(
                "/v1/doctor",
                headers=[
                    ("authorization", f"Bearer {AUTH_TOKEN}"),
                    ("authorization", f"Bearer {AUTH_TOKEN}"),
                ],
            )
        assert [missing.status_code, wrong.status_code, duplicate.status_code] == [
            401,
            401,
            401,
        ]
        assert all(
            response.json()["refusal_code"] == "OEOS_AUTHENTICATION_REQUIRED"
            for response in (missing, wrong, duplicate)
        )
        assert executor.calls == 0

    with pytest.raises(ValueError, match="256 bits"):
        create_app(service, bearer_token="short")


def test_validation_is_strict_bounded_and_does_not_echo_submitted_values() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store)
        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            marker = "PRIVATE-CANARY"
            malformed = submission()
            malformed["task_id"] = marker
            malformed["action_limits"]["mutating"] = 1
            response = http.post("/v1/tasks", json=malformed)
            assert response.status_code == 422
            assert marker not in response.text
            assert len(response.content) < 4096

            nested = submission()
            nested["encrypted_request_ref"]["phantom"] = marker
            nested_response = http.post("/v1/tasks", json=nested)
            assert nested_response.status_code == 422
            assert marker not in nested_response.text


def test_cli_calls_the_same_service_for_submit_status_events_and_cancel() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        output = StringIO()
        args = [
            "submit",
            "--task-id",
            "task-001",
            "--idempotency-key",
            "idem-001",
            "--task-family",
            "code.review",
            "--repository",
            "dbccpage/anomalonpy",
            "--head",
            "1" * 40,
            "--encrypted-request-ref",
            json.dumps(submission()["encrypted_request_ref"], sort_keys=True),
            "--skill",
            "techne-github",
            "--policy-digest",
            DIGEST_B,
        ]
        assert main(args, service=service, output=output) == 0
        assert json.loads(output.getvalue())["state"] == "QUEUED"

        for command in (["status", "task-001"], ["events", "task-001"]):
            output = StringIO()
            assert main(command, service=service, output=output) == 0
            assert json.loads(output.getvalue())
        output = StringIO()
        assert main(["cancel", "task-001"], service=service, output=output) == 0
        assert json.loads(output.getvalue())["state"] == "CANCELLED"
        assert executor.calls == 0


def test_cli_input_requires_and_binds_a_complete_encrypted_reference() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store, ExecutionDispositionV1.NEEDS_INPUT)
        service.submit(
            __import__(
                "omega_engine_operating_system.entrypoints.api",
                fromlist=["TaskSubmitRequest"],
            )
            .TaskSubmitRequest(**submission())
            .to_domain()
        )
        waiting = service.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT

        output = StringIO()
        assert (
            main(
                [
                    "input",
                    "task-001",
                    json.dumps(encrypted_input_reference(), sort_keys=True),
                ],
                service=service,
                output=output,
            )
            == 0
        )
        assert json.loads(output.getvalue())["state"] == "QUEUED"

        rejected = StringIO()
        assert (
            main(
                ["input", "task-001", DIGEST_C],
                service=service,
                output=rejected,
            )
            == 2
        )
        assert json.loads(rejected.getvalue())["refusal_code"] == (
            "INVALID_ENCRYPTED_ARTIFACT_REF"
        )


def test_architecture_has_no_operations_fastapi_or_reverse_infrastructure_import() -> (
    None
):
    root = Path(__file__).resolve().parents[2]
    operations = root / "omega_engine_operations"
    oeos = root / "omega_engine_operating_system"
    forbidden_fastapi = []
    forbidden_infrastructure = []
    for path in operations.rglob("*.py"):
        if "tests" in path.parts or "verification" in path.parts:
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom) and (node.module or "").startswith(
                "omega_engine_operating_system.infrastructure"
            ):
                forbidden_infrastructure.append(path.relative_to(root).as_posix())
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id == "FastAPI"
            ):
                forbidden_fastapi.append(path.relative_to(root).as_posix())
    assert forbidden_fastapi == []
    assert forbidden_infrastructure == []
    assert not (operations / "__main__.py").exists()
    assert not (operations / "cli.py").exists()
    assert not (operations / "entrypoints/cli.py").exists()
    assert not (operations / "frontend/api/internal_api.py").exists()

    forbidden_domain_imports = {
        "fastapi",
        "sqlite3",
        "subprocess",
        "omega_engine_operations",
        "omega_engine_providers",
    }
    for path in (oeos / "domain").rglob("*.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        imported = {
            name.name.split(".")[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.Import)
            for name in node.names
        } | {
            (node.module or "").split(".")[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.ImportFrom) and node.level == 0
        }
        assert imported.isdisjoint(forbidden_domain_imports), (path, imported)

    fastapi_constructors = []
    for path in oeos.rglob("*.py"):
        if "tests" in path.parts:
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        if any(
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "FastAPI"
            for node in ast.walk(tree)
        ):
            fastapi_constructors.append(path.relative_to(root).as_posix())
    assert fastapi_constructors == [
        "omega_engine_operating_system/entrypoints/api.py"
    ]
