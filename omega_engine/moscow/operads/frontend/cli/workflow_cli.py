from omega_engine.moscow.operads.infrastructure.native_workflow_runtime import build_workflow_validator

"""CLI adapters: OEOP plans; Woland owns comparison execution."""
from pathlib import Path
from ...application.queries.validate_workflows import ValidateWorkflowsHandler
from ...application.workflow_planner import plan_workflow
from ...contracts.claim_hygiene_v1 import EFFECTS
from ...contracts.typed_workflow_v1 import TypedWorkflowWireV1
from ...contracts.workflow_comparison_v1 import WorkflowComparisonRequestV1
from ...contracts.workflow_comparison_v2 import WorkflowComparisonRequestV2
from ...contracts.workflow_comparison_v3 import WorkflowComparisonRequestV3
from ...contracts.workflow_comparison_v4 import WorkflowComparisonRequestV4
from ...contracts.workflow_planning_v1 import parse_planning_request
from ...domain.anti_skills.json_wire import loads_strict_json
from ...contracts.typed_capabilities_v1 import canonical_bytes
from ...domain.value_objects.planning import PlanSearchRequestV1


def configure(subparsers):
    rescore = subparsers.add_parser(
        "rescore-workflow", help="Reevaluate retained responses without provider calls"
    )
    rescore.add_argument("--input-directory", type=Path, required=True)
    rescore.add_argument("--output-directory", type=Path, required=True)
    rescore.add_argument("--expected-receipt-digest", required=True)
    plan = subparsers.add_parser(
        "plan-workflow", help="Bounded typed search in the claim-hygiene catalog"
    )
    plan.add_argument(
        "--request",
        type=Path,
        help="Explicit full port contracts; defaults to Paper, Code -> Audit",
    )
    plan.add_argument("--out", default="")
    compare = subparsers.add_parser("compare-workflow", help="Run a bounded Woland comparison")
    compare.add_argument("--request", type=Path, required=True)
    compare.add_argument("--output-directory", type=Path, required=True)
    compare.add_argument("--env-file", type=Path)


def run(args):
    from omega_engine_woland.infrastructure.claim_hygiene_runtime import ClaimHygieneRuntime

    root = Path(args.workspace).resolve()
    if args.command == "rescore-workflow":
        from omega_engine_woland.infrastructure.workflow_comparison_rescore import rescore_workflow

        report = rescore_workflow(
            input_directory=args.input_directory,
            output_directory=args.output_directory,
            repo_root=root,
            expected_receipt_digest=args.expected_receipt_digest,
        )
        return (
            {
                key: report[key]
                for key in (
                    "status",
                    "completed_pairs",
                    "agreements",
                    "routes",
                    "new_attempts",
                    "new_cost_microusd",
                    "aggregate_budget",
                    "receipt_digest",
                )
            },
            "",
            0 if report["status"] == "COMPLETED" else 1,
        )
    if args.command == "compare-workflow":
        from omega_engine_woland.infrastructure.workflow_comparison import compare_workflow

        raw = args.request.read_bytes()
        if len(raw) > 131072:
            raise ValueError("COMPARISON_REQUEST_TOO_LARGE")
        payload = loads_strict_json(raw.decode("utf8"))
        contract = {
            "oeop.workflow-comparison-request.v2": WorkflowComparisonRequestV2,
            "oeop.workflow-comparison-request.v3": WorkflowComparisonRequestV3,
            "oeop.workflow-comparison-request.v4": WorkflowComparisonRequestV4,
        }.get(payload.get("schema_version"), WorkflowComparisonRequestV1)
        request = contract.model_validate_json(canonical_bytes(payload))
        report = compare_workflow(
            request, repo_root=root, output_directory=args.output_directory, env_file=args.env_file
        )
        summary = {
            key: report[key]
            for key in (
                "status",
                "authority_effect",
                "admission",
                "completed_pairs",
                "agreements",
                "calls_attempted",
                "receipt_digest",
                "routes",
            )
        }
        summary.update(
            report_path=str(args.output_directory.resolve() / "report.json"),
            stop_code=report.get("stop_code"),
        )
        return summary, "", 0 if report["status"] == "COMPLETED" else 1
    runtime = ClaimHygieneRuntime(root)
    ops = [doc.operations[0] for doc in runtime.family.documents]
    request = (
        parse_planning_request(args.request.read_bytes())
        if args.request
        else PlanSearchRequestV1(
            (ops[0].inputs[0], ops[1].inputs[0]),
            ops[-1].output,
            frozenset(str(op.operation_id) for op in ops),
            EFFECTS,
        )
    )
    planning = plan_workflow(
        request, runtime.family.documents, validate_graph=build_workflow_validator().handle
    )
    if planning.is_err:
        raise planning.error
    result = planning.value
    payload = {
        "schema_version": "oeop.workflow-planning-result.v1",
        "authority_effect": "None",
        "admission": "Unadmitted",
        "status": result.status,
        "enumeration_complete": result.enumeration_complete,
        "expanded_states": result.expanded_states,
        "excluded_operations": result.excluded_operations,
        "candidates": [
            {
                "workflow": TypedWorkflowWireV1.from_domain(c.workflow).model_dump(mode="json"),
                "syntax_digest": c.syntax_digest,
                "workflow_digest": c.compiled.workflow_digest,
                "plan_digest": c.compiled.plan.plan_digest,
                "source_bindings": c.compiled.plan.source_digests,
                "operation_count": c.compiled.plan.operation_count,
                "instruction_bytes": c.compiled.plan.instruction_bytes,
            }
            for c in result.candidates
        ],
    }
    return payload, args.out, 0 if result.candidates else 1
