"""Meta-operad execution and explicit trace administration."""

import argparse
import json
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Sequence

from omega_engine_operations.domain.rop.result import Err
from omega_engine.moscow.operads.domain.ddc_execution.execution_plan import ExecutionPlan
from omega_engine.moscow.operads.domain.ddc_execution.operad_domain_error import OperadDomainError
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import _json
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import CONTROL_LIMIT
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_trace_registration import (
    FileTraceRegistration,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.runtime import (
    build_meta_operad_engine,
    find_repo_root,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage


def _require(args, *names):
    for name in names:
        if getattr(args, name) is None:
            raise TraceError(
                "TRACE_ARGUMENT_REQUIRED", "--" + name.replace("_", "-") + " is required"
            )


def _admin(args, root):
    storage = FileTraceStorage(root)
    action = args.trace_action
    if action == "cutover":
        _require(args, "cutover_file")
        with Path(args.cutover_file).open("rb") as handle:
            sources = _json(handle.read(CONTROL_LIMIT + 1), CONTROL_LIMIT)
        return FileTraceRegistration(root).establish_cutover(sources)
    _require(args, "skill_id")
    if action in ("status", "recover"):
        _require(args, "trace_id")
        return build_meta_operad_engine(root).status(
            args.skill_id, args.trace_id, args.operation_id, args.agent
        )
    if action == "initialize":
        _require(args, "trace_id")
        return storage.initialize_trace(args.skill_id, args.trace_id)
    if action == "repair-provisioning":
        _require(args, "trace_id", "expected_index_digest", "explanation")
        return storage.repair_provisioning(
            args.skill_id,
            args.trace_id,
            args.expected_index_digest,
            args.expected_issuance_digest,
            args.expected_control_digest,
            args.explanation,
        )
    if action in ("register", "adopt"):
        _require(args, "signature", "source_digest")
        if action == "register":
            return storage.register_trace(args.skill_id, args.signature, args.source_digest)
        _require(args, "expected_report_digest")
        return storage.adopt_trace(
            args.skill_id, args.signature, args.source_digest, args.expected_report_digest
        )
    _require(
        args, "trace_id", "operation_id", "request_digest", "expected_control_digest", "explanation"
    )
    return storage.close_unknown(
        args.skill_id,
        args.trace_id,
        args.operation_id,
        args.request_digest,
        args.expected_control_digest,
        args.explanation,
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Declared operad execution (AuthorityEffect: None)"
    )
    parser.add_argument("skill_id", nargs="?")
    parser.add_argument("--agent")
    parser.add_argument("--input", nargs="*", default=[])
    parser.add_argument("--output")
    parser.add_argument("--operation-id")
    parser.add_argument("--expected-report-digest")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--repo-root", type=Path)
    parser.add_argument(
        "--trace-action",
        choices=(
            "cutover",
            "register",
            "initialize",
            "adopt",
            "status",
            "recover",
            "repair-provisioning",
            "close-unknown",
        ),
    )
    parser.add_argument("--trace-id")
    parser.add_argument("--signature")
    parser.add_argument("--source-digest")
    parser.add_argument("--cutover-file")
    parser.add_argument("--request-digest")
    parser.add_argument("--expected-control-digest")
    parser.add_argument("--expected-index-digest")
    parser.add_argument("--expected-issuance-digest")
    parser.add_argument("--explanation")
    args = parser.parse_args(argv)
    try:
        if args.dry_run and args.trace_action:
            raise TraceError(
                "TRACE_ARGUMENT_INVALID", "Dry run cannot be combined with trace administration"
            )
        root = args.repo_root or find_repo_root()
        if args.trace_action:
            result = _admin(args, root)
        else:
            _require(args, "skill_id")
            result = build_meta_operad_engine(root).execute_morphism(
                args.skill_id,
                args.input,
                agent_id=args.agent,
                output_hint=args.output,
                dry_run=args.dry_run,
                operation_id=args.operation_id,
                expected_report_digest=args.expected_report_digest,
            )
        if isinstance(result, Err):
            print(f"[OPERAD_REFUSED] {result.error.code}: {result.error.detail}", file=sys.stderr)
            return 1
        value = result.value
        if args.trace_action:
            if value is None:
                payload = {"state": "CUTOVER_ESTABLISHED"}
            elif isinstance(value, str):
                payload = {"state": "NEW", "trace_id": value}
            else:
                payload = {
                    "state": value.state,
                    "trace_id": value.trace_id,
                    "operation_id": value.operation_id,
                    "request_digest": value.request_digest,
                    "report_digest": value.report_digest,
                    "control_digest": value.control_digest,
                }
                if value.record is not None:
                    payload.update(
                        run_index=value.run_index,
                        run_digest=value.run_digest,
                        record=asdict(value.record),
                        report=asdict(value.report),
                    )
                if value.refusal is not None:
                    payload["refusal"] = {
                        "code": value.refusal.code,
                        "message": value.refusal.detail,
                    }
            print(json.dumps({**payload, "authority_effect": "None"}, sort_keys=True))
        elif isinstance(value, ExecutionPlan):
            print(f"=== OPERAD METASKILL ENGINE: {args.skill_id} [DRY_RUN_PLAN] ===")
            print("  Evaluation: not executed; residual unmeasured; evidence unchanged")
        else:
            print(f"=== OPERAD METASKILL ENGINE: {args.skill_id} [EXECUTED] ===")
            print(f"  Residual: {value.record.residual_before} -> {value.record.residual_after}")
            print(f"  Output: {value.record.output.path} (sha256: {value.record.output.sha256})")
        print("  AuthorityEffect: None")
        return 0
    except OperadDomainError as exc:
        print(f"[OPERAD_REFUSED] {exc.code}: {exc.detail}", file=sys.stderr)
        return 1
    except OSError as exc:
        print(f"[OPERAD_REFUSED] TRACE_IO_ERROR: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
