"""Command-line interface for the Proposal Fidelity Protocol (PFP).

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import List, Optional


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="pfp",
        description="Proposal Fidelity Protocol (PFP) Clean Architecture CLI",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    # 1. run-demo
    demo_p = subparsers.add_parser("run-demo", help="Execute a PFP demo by ID")
    demo_p.add_argument(
        "demo_id", help="Demo identifier (e.g. demo_000, demo_003, demo_004, demo_sn_000)"
    )

    # 2. verify-contracts
    subparsers.add_parser(
        "verify-contracts",
        help="Request semantic verification (refuses without candidate-bound checking)",
    )

    # 3. evaluate-gates
    gate_p = subparsers.add_parser("evaluate-gates", help="Evaluate Woland Tribunal gates")
    gate_p.add_argument("--candidate-id", default="candidate_cli", help="Candidate identifier")
    gate_p.add_argument("--state-json", help="Path to JSON file containing candidate attestations")

    # 4. assemble
    asm_p = subparsers.add_parser("assemble", help="Assemble a prompt packet")
    asm_p.add_argument("--demo-id", default="demo_000", help="Demo ID")
    asm_p.add_argument("--stage", type=int, default=1, help="Stage index (0-8)")
    asm_p.add_argument("--seed-json", help="Path to JSON file containing seed prompt data")
    asm_p.add_argument(
        "--json", action="store_true", help="Print the full PromptPacket, including system, user and response schema"
    )

    prepare_task = subparsers.add_parser("prepare-task", help="Prepare one typed task turn offline")
    prepare_task.add_argument("task", type=Path)
    prepare_task.add_argument("--attempt", required=True)
    check_task = subparsers.add_parser("check-task", help="Check actual task reply bytes offline")
    check_task.add_argument("task", type=Path)
    check_task.add_argument("reply", type=Path)
    check_task.add_argument("--attempt", required=True)

    from .parser import register_source_bound_checker_subparser

    register_source_bound_checker_subparser(subparsers)
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.command == "code-change-check-source-bound":
        return args.func(args)
    if args.command in ("prepare-task", "check-task"):
        return _task_command(args)
    from ...controllers.pfp_controller import PfpController

    controller = PfpController()

    if args.command == "run-demo":
        res = controller.run_demo(args.demo_id)
        if res.is_ok:
            receipt = res.unwrap()
            label = "PASS" if receipt.all_passed else "FAIL"
            print(
                f"{label}: Demo {receipt.demo_id} executed with terminal status {receipt.terminal_status} (all_passed={receipt.all_passed})"
            )
            print(f"Receipt SHA256: {receipt.receipt_sha256}")
            for check in receipt.checks:
                if not check.passed:
                    detail = check.error_message or check.observed or "Check did not pass"
                    print(f"  {check.name}: {detail}")
            return 0 if receipt.all_passed else 2
        else:
            err = res.unwrap_err()
            print(
                f"FAIL: Demo {args.demo_id} failed: {err.message} (code: {err.code})",
                file=sys.stderr,
            )
            return 1

    elif args.command == "verify-contracts":
        res = controller.verify_normal_forms()
        if res.is_ok:
            receipts = res.unwrap()
            print(f"PASS: Received {len(receipts)} normal-form verification receipts.")
            return 0
        else:
            err = res.unwrap_err()
            print(f"REFUSED: {err.code.value}: {err.message}", file=sys.stderr)
            return 1

    elif args.command == "evaluate-gates":
        state = {}
        if args.state_json:
            with open(args.state_json, "r", encoding="utf-8") as f:
                state = json.load(f)
        res = controller.evaluate_gates(args.candidate_id, state)
        if res.is_ok:
            receipt = res.unwrap()
            print(f"Status: {receipt.terminal_disposition} (all_passed={receipt.all_passed})")
            print(f"Receipt SHA256: {receipt.receipt_sha256}")
            return 0 if receipt.all_passed else 2
        else:
            err = res.unwrap_err()
            print(f"FAIL: Gate evaluation failed: {err.message}", file=sys.stderr)
            return 1

    elif args.command == "assemble":
        seed = {}
        if args.seed_json:
            with open(args.seed_json, "r", encoding="utf-8") as f:
                seed = json.load(f)
        res = controller.assemble_prompt(args.demo_id, args.stage, seed)
        if res.is_ok:
            packet = res.unwrap()
            if args.json:
                print(json.dumps(packet.model_dump(mode="json"), ensure_ascii=True))
            else:
                print(f"PASS: Assembled prompt for {packet.demo_id}, stage {packet.stage}")
                print(f"System SHA256: {packet.system_sha256}")
                print(f"User SHA256: {packet.user_sha256}")
                print(f"Schema SHA256: {packet.schema_sha256}")
            return 0
        else:
            err = res.unwrap_err()
            print(f"FAIL: Assembly failed: {err.message}", file=sys.stderr)
            return 1

    return 0


def _task_command(args) -> int:
    from ...domain.contracts.pfp_runtime import PfpPromptTemplate, PfpTaskPrompt
    from ...domain.pfp_ingress import strict_json
    from ...use_cases.pfp_prompt import PreparePfpTaskTurnUseCase
    from ...use_cases.pfp_proposal import CheckPfpTaskTurnUseCase

    try:
        data = strict_json(args.task.read_bytes().decode("utf-8"))
        required = {"task_id", "objective", "input", "answer_schema"}
        optional = {"checker_required", "allowed_operations", "stopping_bounds"}
        if (type(data) is not dict or not required <= set(data)
                or set(data) - required - optional
                or type(data["objective"]) is not str
                or not data["objective"].strip()
                or type(data.get("checker_required", False)) is not bool):
            raise ValueError("INVALID_TASK_SPECIFICATION")
        objective = data["objective"]
        constraints = {key: data[key] for key in ("allowed_operations", "stopping_bounds") if key in data}
        if constraints:
            objective += "\nDeclared task limits: " + json.dumps(constraints, sort_keys=True)
        task = PfpTaskPrompt(data["task_id"], objective, data["input"], data["answer_schema"])
        template = PfpPromptTemplate(
            "Complete the supplied task within its declared operations and limits.",
            "[USER PROMPT]", {},
        )
        prompt = PreparePfpTaskTurnUseCase().execute(template, task, args.attempt)
        if args.command == "prepare-task":
            print(json.dumps(prompt.to_dict(), ensure_ascii=True, sort_keys=True))
            return 0
        result = CheckPfpTaskTurnUseCase().execute(
            task, prompt, args.reply.read_bytes(),
            require_checker=data.get("checker_required", False),
        )
        result["provider_calls"] = 0
        print(json.dumps(result, ensure_ascii=True, sort_keys=True))
        return 0 if result["schema_valid"] and result["status"] == "PROVIDER_COMPLETED" else 2
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(json.dumps(dict(status="REFUSED", reason=str(exc), provider_calls=0,
                              authority_effect="None")))
        return 2


if __name__ == "__main__":
    sys.exit(main())
