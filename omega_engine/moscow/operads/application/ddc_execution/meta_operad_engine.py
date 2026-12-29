"""Execute a declared morphism only through a fresh, durable reservation."""

from collections.abc import Callable, Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.arity_mismatch_error import ArityMismatchError
from omega_engine.moscow.operads.domain.ddc_execution.artifact_custody_port import ArtifactCustodyPort
from omega_engine.moscow.operads.domain.ddc_execution.execution_outcome import ExecutionOutcome
from omega_engine.moscow.operads.domain.ddc_execution.execution_plan import ExecutionPlan
from omega_engine.moscow.operads.domain.ddc_execution.input_snapshot_port import InputSnapshotPort
from omega_engine.moscow.operads.domain.ddc_execution.morphism_evaluator_port import MorphismEvaluatorPort
from omega_engine.moscow.operads.domain.ddc_execution.operad_domain_error import OperadDomainError
from omega_engine.moscow.operads.domain.ddc_execution.operad_operation import OperadOperation
from omega_engine.moscow.operads.domain.ddc_execution.execution_grant_port import ExecutionGrantPort
from omega_engine.moscow.operads.domain.ddc_execution.operad_registry_port import OperadRegistryPort
from omega_engine.moscow.operads.domain.ddc_execution.permission_denied_error import PermissionDeniedError
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import _uuid
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.domain.ddc_execution.trace_execution import make_execution_record
from omega_engine.moscow.operads.domain.ddc_execution.trace_request import TraceRequest
from omega_engine.moscow.operads.domain.ddc_execution.trace_status import TraceStatus
from omega_engine.moscow.operads.domain.ddc_execution.trace_storage_port import TraceStoragePort


class MetaOperadEngineUseCase:
    def __init__(
        self,
        *,
        registry: OperadRegistryPort,
        traces: TraceStoragePort,
        evaluator: MorphismEvaluatorPort,
        artifacts: ArtifactCustodyPort,
        inputs: InputSnapshotPort,
        clock: Callable[[], str],
    ) -> None:
        self.registry = registry
        self.traces = traces
        self.evaluator = evaluator
        self.artifacts = artifacts
        self.inputs = inputs
        self.clock = clock

    def resolve_operation(self, skill_id: str) -> Result[OperadOperation, OperadDomainError]:
        return self.registry.resolve_operation(skill_id)

    def check_agent_license(
        self, agent_id: str | None, skill_id: str
    ) -> Result[None, OperadDomainError]:
        return self.registry.check_agent_license(agent_id, skill_id)

    def status(
        self, skill_id: str, trace_id: str, operation_id: str | None, agent_id: str | None
    ) -> Result[TraceStatus, OperadDomainError]:
        if not agent_id:
            return Err(PermissionDeniedError("", "Status requires an explicit licensed agent"))
        authorized = self.check_agent_license(agent_id, skill_id)
        if isinstance(authorized, Err):
            return authorized
        return self.traces.status(skill_id, trace_id, operation_id)

    def _outcome(self, status: TraceStatus) -> Result[ExecutionOutcome, OperadDomainError]:
        if status.state in ("COMMITTED", "LEGACY"):
            return Ok(ExecutionOutcome(status.record, status.report))
        if status.state == "REFUSED":
            return Err(status.refusal)
        return Err(
            TraceError(
                "OUTCOME_UNKNOWN",
                "This operation was reserved; retry does not authorize evaluation",
            )
        )

    def _record_refusal(
        self, grant: ExecutionGrantPort, error: OperadDomainError
    ) -> Result[ExecutionOutcome, OperadDomainError]:
        recorded = self.traces.record_refusal(grant, error)
        if isinstance(recorded, Err):
            return recorded
        return self._outcome(recorded.value)

    def execute_morphism(
        self,
        skill_id: str,
        inputs: Sequence[str],
        agent_id: str | None = None,
        output_hint: str | None = None,
        dry_run: bool = False,
        *,
        operation_id: str | None = None,
        expected_report_digest: str | None = None,
    ) -> Result[ExecutionOutcome | ExecutionPlan, OperadDomainError]:
        resolved = self.resolve_operation(skill_id)
        if isinstance(resolved, Err):
            return resolved
        operation = resolved.value
        authorized = self.check_agent_license(agent_id, operation.skill_id)
        if isinstance(authorized, Err):
            return authorized
        if (
            not isinstance(inputs, Sequence)
            or isinstance(inputs, (str, bytes))
            or any(type(item) is not str for item in inputs)
        ):
            return Err(
                TraceError("INPUT_SNAPSHOT_INVALID", "Inputs must be a sequence of text labels")
            )
        if dry_run:
            if inputs and len(inputs) != operation.arity:
                return Err(ArityMismatchError(operation.skill_id, operation.arity, len(inputs)))
            return Ok(ExecutionPlan(operation, tuple(inputs), agent_id, output_hint))
        described = self.evaluator.describe(operation.skill_id)
        if isinstance(described, Err):
            return described
        descriptor = described.value
        valid_descriptor = descriptor.validate()
        if isinstance(valid_descriptor, Err):
            return valid_descriptor
        if not agent_id:
            return Err(PermissionDeniedError("", "Execution requires an explicit licensed agent"))
        if len(inputs) != operation.arity:
            return Err(ArityMismatchError(operation.skill_id, operation.arity, len(inputs)))
        if operation_id is None:
            return Err(
                TraceError("OPERATION_ID_REQUIRED", "Supply a caller-owned UUID before execution")
            )
        try:
            _uuid(operation_id)
        except TraceError as exc:
            return Err(exc)
        current = self.traces.status(operation.skill_id)
        if isinstance(current, Err):
            return current
        if current.value.state != "INITIALIZED":
            return Err(
                TraceError(
                    "TRACE_UNINITIALIZED",
                    "Initialize the explicitly provisioned trace before execution",
                )
            )
        signature = f"({', '.join(operation.signature.source_colours)}) -> {operation.signature.target_colour}"
        if current.value.report.signature != signature:
            return Err(
                TraceError(
                    "TRACE_IDENTITY_MISMATCH", "Trace signature differs from the declared operation"
                )
            )
        if descriptor.history_mode == "pinned":
            if expected_report_digest is None:
                return Err(
                    TraceError(
                        "TRACE_SNAPSHOT_REQUIRED",
                        "A history-dependent evaluator requires an explicit report digest",
                    )
                )
            if expected_report_digest != current.value.report_digest:
                # An explicit status lookup still retrieves older committed
                # outcomes without resolving their former inputs/evaluator.
                previous = self.traces.status(
                    operation.skill_id, current.value.trace_id, operation_id
                )
                if isinstance(previous, Err) or previous.value.state == "NOT_FOUND":
                    return Err(
                        TraceError(
                            "STALE_TRACE_STATE", "Requested history snapshot is no longer current"
                        )
                    )
        elif expected_report_digest is not None:
            return Err(
                TraceError(
                    "EVALUATOR_BINDING_INVALID",
                    "Independent evaluator cannot consume a history pin",
                )
            )
        prepared = self.inputs.prepare(inputs, descriptor)
        if isinstance(prepared, Err):
            return prepared
        request = TraceRequest(
            current.value.trace_id,
            operation_id,
            operation.skill_id,
            agent_id,
            signature,
            descriptor,
            prepared.value,
            output_hint,
            expected_report_digest,
        )
        reserved = self.traces.reserve(request)
        if isinstance(reserved, Err):
            return reserved
        grant = reserved.value.grant
        if grant is None:
            return self._outcome(reserved.value.status)
        consumed = grant.consume()
        if isinstance(consumed, Err):
            return consumed
        # Programmer exceptions are deliberately not converted into data
        # refusals. The durable reservation remains OUTCOME_UNKNOWN.
        evaluated = self.evaluator.evaluate(
            operation.skill_id,
            prepared.value,
            output_hint,
            history=current.value.report if descriptor.history_mode == "pinned" else None,
        )
        if isinstance(evaluated, Err):
            return self._record_refusal(grant, evaluated.error)
        observed = evaluated.value
        record = make_execution_record(operation, prepared.value, observed, self.clock())
        if isinstance(record, Err):
            return self._record_refusal(grant, record.error)
        if observed.findings_count != 0:
            return self._record_refusal(
                grant,
                TraceError(
                    "MORPHISM_EVALUATION_REFUSED",
                    f"Evaluator reported {observed.findings_count} findings",
                ),
            )
        verified = self.artifacts.verify(observed.output_path, observed.output_sha256)
        if isinstance(verified, Err):
            return self._record_refusal(grant, verified.error)
        appended = self.traces.append_run(grant, record.value)
        if isinstance(appended, Err):
            if appended.error.code in (
                "STALE_TRACE_STATE",
                "EVALUATOR_CONTRACT_VIOLATION",
                "TRACE_INVALID",
            ):
                return self._record_refusal(grant, appended.error)
            return appended
        return self._outcome(appended.value)
