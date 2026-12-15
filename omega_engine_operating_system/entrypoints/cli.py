"""Canonical command-line adapter for the OEOS task service.

The CLI receives a composed service; importing it cannot construct a provider,
worker, database, or policy. AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence

from ..application import TaskService, TaskServiceError, TaskStoreError
from ..domain import (
    ActionLimitsV1,
    EncryptedArtifactRefV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    canonical_json,
)
from .api import task_view


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="oeos", description="Governed local OEOS task lifecycle"
    )
    commands = parser.add_subparsers(dest="command", required=True)

    submit = commands.add_parser("submit", help="Submit one encrypted-reference task")
    submit.add_argument("--task-id", required=True)
    submit.add_argument("--idempotency-key", required=True)
    submit.add_argument("--task-family", required=True)
    submit.add_argument("--repository", required=True)
    submit.add_argument("--head", required=True)
    submit.add_argument(
        "--encrypted-request-ref",
        required=True,
        help="Canonical EncryptedArtifactRefV1 JSON (metadata only)",
    )
    submit.add_argument("--skill", action="append", default=[])
    submit.add_argument("--policy-digest", required=True)
    submit.add_argument("--mutating", action="store_true")
    submit.add_argument("--max-steps", type=int, default=100)
    submit.add_argument("--max-wall-seconds", type=int, default=3600)
    submit.add_argument("--max-cost-microunits", type=int, default=0)

    for name in ("status", "events", "cancel"):
        command = commands.add_parser(name)
        command.add_argument("task_id")
    task_input = commands.add_parser("input")
    task_input.add_argument("task_id")
    task_input.add_argument(
        "encrypted_input_ref",
        help="Canonical EncryptedArtifactRefV1 JSON (metadata only)",
    )
    outcome = commands.add_parser("outcome")
    outcome.add_argument("task_id")
    outcome.add_argument("outcome_code")
    outcome.add_argument("evidence_digest")
    commands.add_parser("capabilities")
    commands.add_parser("doctor")
    commands.add_parser("run-next", help="Run one queued task in this process")
    return parser


def _artifact_reference(value: str) -> EncryptedArtifactRefV1:
    try:
        reference_value = json.loads(value)
    except (TypeError, ValueError) as exc:
        raise TaskInvariantError(
            "INVALID_ENCRYPTED_ARTIFACT_REF", "encrypted reference is not JSON"
        ) from exc
    if type(reference_value) is not dict:
        raise TaskInvariantError(
            "INVALID_ENCRYPTED_ARTIFACT_REF", "encrypted reference must be an object"
        )
    return EncryptedArtifactRefV1.from_canonical(reference_value)


def _envelope(args: argparse.Namespace) -> TaskEnvelopeV1:
    return TaskEnvelopeV1(
        task_id=args.task_id,
        idempotency_key=args.idempotency_key,
        task_family=args.task_family,
        repository=args.repository,
        repository_head_sha=args.head,
        encrypted_request_ref=_artifact_reference(args.encrypted_request_ref),
        requested_skills=tuple(sorted(set(args.skill))),
        action_limits=ActionLimitsV1(
            mutating=args.mutating,
            max_steps=args.max_steps,
            max_wall_seconds=args.max_wall_seconds,
            max_cost_microunits=args.max_cost_microunits,
        ),
        policy_digest=args.policy_digest,
    )


def dispatch(args: argparse.Namespace, service: TaskService) -> object:
    if args.command == "submit":
        return task_view(service.submit(_envelope(args)))
    if args.command == "status":
        return task_view(service.get(args.task_id))
    if args.command == "events":
        return [event.to_canonical() for event in service.events(args.task_id)]
    if args.command == "cancel":
        return task_view(service.cancel(args.task_id))
    if args.command == "input":
        return task_view(
            service.provide_input(
                args.task_id, _artifact_reference(args.encrypted_input_ref)
            )
        )
    if args.command == "outcome":
        return task_view(
            service.record_outcome(
                args.task_id, args.outcome_code, args.evidence_digest
            )
        )
    if args.command == "capabilities":
        return service.capabilities().to_canonical()
    if args.command == "doctor":
        return service.doctor()
    if args.command == "run-next":
        task = service.run_next()
        return (
            {"authority_effect": "None", "status": "EMPTY"}
            if task is None
            else task_view(task)
        )
    raise TaskServiceError("UNKNOWN_COMMAND", "CLI command is unavailable")


def main(
    argv: Sequence[str] | None = None,
    *,
    service: TaskService,
    output=None,
) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        value = dispatch(args, service)
    except (TaskInvariantError, TaskServiceError, TaskStoreError) as exc:
        target = output if output is not None else __import__("sys").stderr
        target.write(
            canonical_json(
                {
                    "authority_effect": "None",
                    "refusal_code": exc.code,
                    "status": "REFUSED",
                }
            )
            + "\n"
        )
        return 2
    target = output if output is not None else __import__("sys").stdout
    target.write(canonical_json(value) + "\n")
    return 0


__all__ = ["build_parser", "dispatch", "main"]
