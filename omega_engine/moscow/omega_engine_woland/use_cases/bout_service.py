"""Application use case admitting a 7-Act Woland Swarm bout and running it natively.

Woland is the single point of entry that renders the final verdict on a
Symbol Game answer, so the verdict is computed only from bound, exact evidence:
the carrier measurement (exact rationals behind a verified certificate) and the
challenge checker's verdict bound to the candidate bytes and the checker
receipt digest. Narrative, keywords and thresholds decide nothing.

This module is a use case. It never imports the composition root; runtimes,
scorers, checkers and the intelligence root are injected (see
``omega_engine_woland.runtime.build_woland_service``). A missing collaborator is
a typed refusal or an honest ``NOT_MEASURED``, never a silent default.

Origin: omega_engine_woland.use_cases.bout_service.
A recorded bout is a proposal and does not claim external admission.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable
from pathlib import Path
from typing import Any

from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)
from omega_engine_governance.domain.intelligence_community import (
    canonical_intelligence_route,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.estate_ports import AntiSkillGatePort
from omega_engine_woland.domain.intelligence_digestion import IntelligenceCollectionPort
from omega_engine_woland.domain.native import NativeOperationPort

from ..domain.graph_ports import GraphExecutionPort, GraphRunReferenceV1
from ..domain.graph_task import GraphTaskV1
from ..domain.instruction_ingress import (
    InstructionIngressReceiptV1,
    instruction_request_digest,
)
from ..domain.models import (
    WolandBoutOutcomeV1,
    WolandBoutRequestV1,
)
from ..domain.ports import (
    InstructionIngressPort,
    LearningCompletionPort,
    NativeBoutExecutionPort,
)
from ..domain.specialization import SwarmTypeV1
from .anti_skill_predispatch import require_pre_dispatch_clear
from .persistence import (
    run_directory_name,
)

_LOCUS = "omega_engine_woland.use_cases.bout_service"

REFUSAL_BUNDLE_SCHEMA = "omega.woland.refusal-bundle.v1"

IntelligenceRootResolver = Callable[[], Result[Path, Refusal]]


class WolandSwarmService:
    """Admits a Woland bout and runs it on the native (Rust) host.

    ``native_execution`` runs the seven acts in Rust; ``intelligence_root``
    resolves where run folders go when no ``repo_root`` is given. Use
    ``omega_engine_woland.runtime.build_woland_service`` for the production
    wiring. The Python fallback bout that ran the acts on the Python stage
    (initializing ``WolandBoutReceiptV1(..., lean4_proof_hash=None)``) was
    retired on 2026-10-27.
    """

    def __init__(
        self,
        repo_root: Path | str | None = None,
        intelligence_root: IntelligenceRootResolver | None = None,
        intelligence_path: Callable[[Path, str], Path] | None = None,
        learning_completion: LearningCompletionPort | None = None,
        intelligence_collection: IntelligenceCollectionPort | None = None,
        graph_execution: GraphExecutionPort | None = None,
        native_execution: NativeBoutExecutionPort | None = None,
        instruction_ingress: InstructionIngressPort | None = None,
        require_instruction_ingress: bool = False,
        anti_skill_gate: AntiSkillGatePort | None = None,
        *,
        native_support: NativeOperationPort,
    ) -> None:
        self._native_support = native_support
        self.repo_root = Path(repo_root) if repo_root else None
        self.intelligence_root = intelligence_root
        # Standalone defaults are canonical; production also validates custody metadata.
        self.intelligence_path = intelligence_path or (
            lambda root, relative: root / canonical_intelligence_route(relative)
        )
        self.learning_completion = learning_completion
        self.intelligence_collection = intelligence_collection
        self.learning_residuals: list[Refusal] = []
        self.collection_residuals: list[Refusal] = []
        self.recovery_residuals: list[Refusal] = []
        self.journal_residuals: list[Refusal] = []
        self.graph_execution = graph_execution
        self.native_execution = native_execution
        if type(require_instruction_ingress) is not bool:
            raise TypeError("require_instruction_ingress must be an exact bool")
        self.instruction_ingress = instruction_ingress
        self.require_instruction_ingress = require_instruction_ingress
        self.anti_skill_gate = anti_skill_gate


    def run_graph(self, task: GraphTaskV1, mode: str) -> Result[GraphRunReferenceV1, Refusal]:
        """The graph entry point uses its licensed checker, never the fixed demonstration runner."""
        if self.graph_execution is None:
            return Err(
                Refusal("GRAPH_EXECUTION_UNAVAILABLE", "graph execution ports are unbound", _LOCUS)
            )
        return self.graph_execution.execute(task, mode)


    @property
    def learning_error(self) -> str | None:
        """The last learning-capture failure as ``"Type: message"``; ``None`` when there is none.

        Read-only view of ``learning_residuals``, the typed record.
        """
        if not self.learning_residuals:
            return None
        return self.learning_residuals[-1].message


    def _record_learning_residual(self, code: str, exc: BaseException) -> None:
        self.learning_residuals.append(
            Refusal(code=code, message=f"{type(exc).__name__}: {exc}", locus=_LOCUS)
        )


    def record_learning_init_failure(self, exc: BaseException) -> None:
        """The composition root reports that the learning port could not be built."""
        self._record_learning_residual("LEARNING_INIT_FAILED", exc)


    def _record_collection_residual(self, code: str, exc: BaseException) -> None:
        self.collection_residuals.append(
            Refusal(code=code, message=f"{type(exc).__name__}: {exc}", locus=_LOCUS)
        )


    def record_intelligence_collection_init_failure(self, exc: BaseException) -> None:
        """The composition root reports that durable source collection is unavailable."""
        self._record_collection_residual("INTELLIGENCE_COLLECTION_INIT_FAILED", exc)


    def record_bout_recovery_failure(self, refusal: Refusal) -> None:
        """The composition root reports that restart reconciliation could not finish."""
        self.recovery_residuals.append(refusal)


    def _notify_learning(self, directory: str, outcome: str) -> None:
        if self.intelligence_collection is None:
            if not any(
                residual.code == "INTELLIGENCE_COLLECTION_UNBOUND"
                for residual in self.collection_residuals
            ):
                self.collection_residuals.append(
                    Refusal(
                        code="INTELLIGENCE_COLLECTION_UNBOUND",
                        message="no durable intelligence collection port is configured",
                        locus=_LOCUS,
                    )
                )
        else:
            try:
                self.intelligence_collection.collect(
                    directory,
                    outcome=outcome,
                    origin="woland",
                    producer_id="omega_woland",
                )
            except Exception as exc:
                # The parent verdict is final. A failed durable handoff remains
                # a distinct obstruction instead of being relabelled as a bout
                # failure or silently dropped.
                self._record_collection_residual("INTELLIGENCE_COLLECTION_FAILED", exc)
        if self.learning_completion is not None:
            try:
                self.learning_completion.completed(directory, outcome=outcome)
            except Exception as exc:
                # Persistence and the parent's verdict are already final.
                # Surface capture failure separately, never replace that verdict.
                self._record_learning_residual("LEARNING_CAPTURE_FAILED", exc)


    def _woland_output(self, root: Path) -> Path:
        return self.intelligence_path(root, "_intelligence/_woland")


    def _resolve_repo_root(self) -> Result[Path, Refusal]:
        if self.repo_root is not None:
            return Ok(self.repo_root)
        if self.intelligence_root is not None:
            return self.intelligence_root()
        return Err(
            Refusal(
                code="WOLAND_OUTPUT_ROOT_UNRESOLVED",
                message="no repository root or intelligence-root resolver was injected",
                locus=_LOCUS,
            )
        )


    def _ingress_unbound(self, request: WolandBoutRequestV1) -> Refusal | None:
        if self.instruction_ingress is not None:
            return None
        if self.require_instruction_ingress or not request.fixture_mode:
            return Refusal(
                "INSTRUCTION_INGRESS_UNBOUND",
                "no independent instruction admission verifier is bound",
                _LOCUS,
            )
        return None


    def _receive_instruction_ingress(self, request: WolandBoutRequestV1):
        try:
            ingress = self.instruction_ingress.pre_dispatch(request)
        except Exception as exc:
            return Err(
                Refusal(
                    "INSTRUCTION_INGRESS_FAILED",
                    f"instruction admission verifier raised {type(exc).__name__}",
                    _LOCUS,
                )
            )
        if not isinstance(ingress, (Ok, Err)):
            return Err(
                Refusal(
                    "INSTRUCTION_INGRESS_INVALID",
                    "instruction ingress returned no typed decision",
                    _LOCUS,
                )
            )
        if isinstance(ingress, Err):
            return ingress
        if type(ingress.value) is not InstructionIngressReceiptV1:
            return Err(
                Refusal(
                    "INSTRUCTION_INGRESS_INVALID",
                    "instruction ingress returned no typed plan-bound receipt",
                    _LOCUS,
                )
            )
        return Ok(ingress.value)


    def _bind_instruction_plan(self, request: WolandBoutRequestV1, receipt: InstructionIngressReceiptV1):
        try:
            request_digest = instruction_request_digest(request)
        except Exception as exc:
            return Err(
                Refusal(
                    "INSTRUCTION_REQUEST_UNBINDABLE",
                    f"request binding failed with {type(exc).__name__}",
                    _LOCUS,
                )
            )
        if receipt.request_digest != request_digest:
            return Err(
                Refusal(
                    "INSTRUCTION_INGRESS_REQUEST_MISMATCH",
                    "instruction receipt does not bind the exact bout request",
                    _LOCUS,
                )
            )
        try:
            return Ok(receipt.native_instruction_plan())
        except (TypeError, ValueError):
            return Err(
                Refusal(
                    "INSTRUCTION_PLAN_PAYLOAD_INVALID",
                    "instruction receipt carries no valid canonical native plan payload",
                    _LOCUS,
                )
            )


    def _missing_plan_bytes(self, request: WolandBoutRequestV1, plan) -> Result[None, Refusal] | None:
        if not request.fixture_mode and plan is None:
            return Err(
                Refusal(
                    "INSTRUCTION_PLAN_BYTES_UNBOUND",
                    "a hash-only ingress receipt cannot authorize native execution",
                    _LOCUS,
                )
            )
        return None


    def _admit_instruction(self, request: WolandBoutRequestV1):
        unbound = self._ingress_unbound(request)
        if unbound is not None:
            return Err(unbound)
        if self.instruction_ingress is None:
            return Ok((None, None))
        received = self._receive_instruction_ingress(request)
        if isinstance(received, Err):
            return received
        bound = self._bind_instruction_plan(request, received.unwrap())
        if isinstance(bound, Err):
            return bound
        missing = self._missing_plan_bytes(request, bound.unwrap())
        if missing is not None:
            return missing
        return Ok((received.unwrap(), bound.unwrap()))


    def _clear_pre_dispatch(self, request: WolandBoutRequestV1, instruction_receipt):
        if request.fixture_mode:
            return None
        cleared = require_pre_dispatch_clear(
            self.anti_skill_gate,
            "omega_engine_woland.bout_service",
            request,
            instruction_receipt,
        )
        if isinstance(cleared, Err):
            return cleared
        return cleared.value


    def _fixture_use_case_type(self, request: WolandBoutRequestV1):
        if not request.fixture_mode:
            return None
        kind = getattr(request, "swarm_type", None)
        if kind in (SwarmTypeV1.SOFTWARE_DEV, "software-dev"):
            from .software_dev_bout_use_case import SoftwareDevBoutUseCase

            return SoftwareDevBoutUseCase
        if kind in (SwarmTypeV1.GOVERNING_COUNCILS, "governing-councils"):
            from .governing_councils_bout_use_case import GoverningCouncilsBoutUseCase

            return GoverningCouncilsBoutUseCase
        if kind in (SwarmTypeV1.THANATOS, "thanatos"):
            from .thanatos_bout_use_case import ThanatosBoutUseCase

            return ThanatosBoutUseCase
        if kind in (SwarmTypeV1.PRODUCT_MGMT, "product-mgmt"):
            from .product_mgmt_bout_use_case import ProductMgmtBoutUseCase

            return ProductMgmtBoutUseCase
        return None


    def _run_fixture_specialist(self, request: WolandBoutRequestV1):
        use_case_type = self._fixture_use_case_type(request)
        if use_case_type is None:
            return None
        root_dir = self._resolve_repo_root()
        repo_path = root_dir.unwrap() if root_dir.is_ok else Path.cwd()
        output_dir = self._woland_output(repo_path)
        use_case = use_case_type(repo_path, native_support=self._native_support)
        res = use_case.execute_bout(request, output_dir=output_dir)
        if res.is_err:
            return res
        outcome = res.unwrap()
        self._notify_learning(
            str(
                output_dir
                / "runs"
                / run_directory_name(request.task_key, native_support=self._native_support)
            ),
            outcome.terminal_verdict,
        )
        return Ok(outcome)


    def _prepare_learning_guidance(self, request: WolandBoutRequestV1) -> str:
        if self.learning_completion is None or request.fixture_mode:
            return ""
        try:
            return self.learning_completion.prepare(request.objective, request.task_key)
        except Exception as exc:
            self._record_learning_residual("LEARNING_PREPARE_FAILED", exc)
            return ""


    def _record_native_residuals(self, residuals) -> None:
        for residual in residuals:
            if residual.code == "BOUT_RECONCILE_INCOMPLETE":
                self.record_bout_recovery_failure(residual)
            else:
                self.journal_residuals.append(residual)


    def _notify_native_result(self, request: WolandBoutRequestV1, root, result):
        if result.is_ok:
            outcome = result.unwrap()
            source = outcome.receipt_path or outcome.working_state_path
            if source:
                self._notify_learning(str(Path(source).parent), outcome.terminal_verdict)
            else:
                self._record_learning_residual(
                    "LEARNING_SOURCE_UNAVAILABLE",
                    ValueError("No final bundle or working checkpoint was retained"),
                )
            return result
        refusal = result.unwrap_err()
        folder = dict(refusal.details).get("refusal_bundle")
        self._notify_learning(
            str(
                folder
                or self._woland_output(root.unwrap())
                / "runs"
                / run_directory_name(request.task_key, native_support=self._native_support)
            ),
            "REFUSE",
        )
        return result


    def _execute_native_path(self, request: WolandBoutRequestV1, native_instruction_plan):
        root = self._resolve_repo_root()
        if root.is_err:
            return Err(root.unwrap_err())
        guidance = self._prepare_learning_guidance(request)
        residuals = getattr(self.native_execution, "residuals", ())
        residual_count = len(residuals)
        result = self.native_execution.execute_bout(
            request,
            repo_root=root.unwrap(),
            learning_guidance=guidance,
            instruction_plan=native_instruction_plan,
        )
        self._record_native_residuals(residuals[residual_count:])
        return self._notify_native_result(request, root, result)


    def execute_bout(self, request: WolandBoutRequestV1) -> Result[WolandBoutOutcomeV1, Refusal]:
        """Run one bout on the native host and return its typed result or refusal."""
        # Ceilings first, before anything is loaded, built, or charged.
        # `WolandBoutRequestV1` enforces the same ceiling at construction; the
        # guard stays so the ordering does not depend on the call site
        # (`test_ingress_ordering` calls it with an unvalidated stand-in).
        check_text_bytes(
            request.objective,
            limit=MAX_ADMITTED_TEXT_BYTES,
            refusal_code=REFUSAL_TEXT_TOO_LARGE,
        )
        # A strict invocation cannot prepare learning guidance or call the
        # native host without an independently bound instruction ingress verifier.
        admitted = self._admit_instruction(request)
        if isinstance(admitted, Err):
            return admitted
        instruction_receipt, native_instruction_plan = admitted.unwrap()
        dispatched = self._clear_pre_dispatch(request, instruction_receipt)
        if isinstance(dispatched, Err):
            return dispatched
        specialist = self._run_fixture_specialist(request)
        if specialist is not None:
            return specialist
        if self.native_execution is None:
            return Err(
                Refusal(
                    "WOLAND_NATIVE_EXECUTION_UNBOUND",
                    "no native bout executor is bound; the Python fallback bout is retired",
                    _LOCUS,
                )
            )
        return self._execute_native_path(request, native_instruction_plan)


def _act_host_start(rt: Any):
    """Bind the bout to a host port before any later act reads a seat reply."""
    host = getattr(rt, "host", None)
    execute = getattr(host, "execute_host_request", None)
    if host is None or not callable(execute):
        return Err(
            Refusal(
                code="HOST_PORT_REQUIRED",
                message="A HostPortV1 must be bound before Act III",
                locus="woland.adversary",
            )
        )
    started = execute(b'{"act":"host_start"}')
    if getattr(started, "is_err", False):
        return Err(started.unwrap_err())
    return None


def _sandbox_danger_probe(ctx: Any):
    from omega_engine_pfp.workflows.families.caller_feedback import HOST_OBSERVERS, host_danger
    from omega_engine_woland.domain.evidence import CheckerVerdict

    def _probe_candidate(cand, c_bytes: bytes):
        if ctx.get("candidate_checker") is None:
            return None
        res = ctx["candidate_checker"].check_candidate(
            run_key=ctx["run_key"],
            objective=ctx["objective"],
            candidate_id=cand.candidate_id,
            candidate_bytes=c_bytes,
            carrier_context=None,
        )
        if getattr(res, "is_err", False):
            ref = res.unwrap_err()
            ev = f"{ref.code}: {ref.message}"
            return (
                host_danger("PUBLIC_CHECK_FAILED", "host.public_smoke", ev, defects=1),
                ev.encode("utf-8"),
                "host.public_smoke",
            )
        chk = res.unwrap()
        if chk.verdict is CheckerVerdict.REJECTED:
            receipt_bytes = chk.checker_receipt_bytes or chk.reason.encode("utf-8")
            observer = chk.checker_id if chk.checker_id in HOST_OBSERVERS else "host.public_smoke"
            danger = host_danger(
                "PUBLIC_CHECK_FAILED",
                observer,
                receipt_bytes.decode("utf-8", errors="replace"),
                defects=1,
            )
            return danger, receipt_bytes, chk.checker_id
        return None

    return _probe_candidate


def execute_7act_adversary_bout(
    profile: Any,
    rt: Any,
    packet: Any,
    *,
    candidate_checker: Any = None,
    immune_store: Any = None,
    lineage_ctx: Any = None,
    native_support: Any = None,
    output_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
    **_ignored: Any,
):
    """Run host start, the Act II gauge-breaker seat, and the shared Act III sieve."""
    from omega_engine_woland.domain.canonical import AUTHORITY_EFFECT_NONE
    from omega_engine_woland.domain.packets import CandidateProposalV1
    from omega_engine_woland.use_cases.act_helpers import execute_act3_epistemic_sieve
    import hashlib

    if profile is None or rt is None or packet is None:
        return Err(
            Refusal(
                code="INVALID_BOUT_ARGS",
                message="Missing runtime or work packet",
                locus="woland.adversary",
            )
        )
    if getattr(rt, "scheduler", None) is None:
        return Err(
            Refusal(
                code="ADVERSARY_SCHEDULER_MISSING",
                message="A scheduler is required to execute an adversary bout",
                locus="woland.adversary",
            )
        )
    if native_support is None:
        return Err(
            Refusal(
                code="NATIVE_SUPPORT_REQUIRED",
                message="native_support must be bound before the bout starts",
                locus="woland.adversary",
            )
        )
    started = _act_host_start(rt)
    if started is not None:
        return started
    seat = getattr(rt, "seat_port", None)
    if seat is None or not hasattr(seat, "reply_for"):
        return Err(
            Refusal(
                code="SEAT_PORT_REQUIRED",
                message="Act II requires a seat port",
                locus="woland.adversary",
            )
        )
    reply = seat.reply_for("act2_panel_debate", "seat_gauge_breaker")
    content = reply.reply_text
    raw = content.encode("utf-8")
    digest = "sha256:" + hashlib.sha256(raw).hexdigest()
    candidate = CandidateProposalV1(
        producer_agent_id="seat_gauge_breaker",
        work_packet_id=packet.packet_id,
        artifact_refs=(digest,),
        prediction_receipt_id="sha256:" + hashlib.sha256(b"act2:" + raw).hexdigest(),
        nonclaims=("Candidate only",),
        authority_effect=AUTHORITY_EFFECT_NONE,
    )
    sieve = execute_act3_epistemic_sieve(
        packet.objective,
        [candidate],
        [{"candidate_id": candidate.candidate_id, "content": content}],
        immune_store=immune_store,
        lineage_ctx=lineage_ctx,
        host_danger_probe=_sandbox_danger_probe(
            {
                "candidate_checker": candidate_checker,
                "run_key": packet.task_key,
                "objective": packet.objective,
            }
        ),
        prompt_utf8_bytes=packet.objective.encode("utf-8"),
        run_key=packet.task_key,
        repo_root=repo_root if repo_root is not None else output_dir,
        return_result=True,
    )
    if sieve.disposition == "HOLD" and any(
        verdict.disposition == "HOLD_OR_REPAIR" for verdict in sieve.per_candidate_verdicts
    ):
        fired = sorted(
            {aid for verdict in sieve.per_candidate_verdicts for aid in verdict.fired_antibody_ids}
        )
        return Err(
            Refusal(
                code="ACT3_IMMUNE_SIEVE_HOLD",
                message=f"Act III immune sieve held candidates; fired antibodies: {fired}",
                locus="woland.adversary",
            )
        )
    return Ok(sieve)


class AdversarySwarmService:
    """Thin delegate onto ``execute_7act_adversary_bout``."""

    def execute_bout(self, profile: Any, rt: Any, packet: Any, **kwargs: Any):
        return execute_7act_adversary_bout(profile, rt, packet, **kwargs)


def create_adversary_circuit_runner(**bound: Any):
    """Return a callable that runs the 7-act bout with bound collaborators."""

    def _run(profile: Any, rt: Any, packet: Any, **kwargs: Any):
        merged = dict(bound)
        merged.update(kwargs)
        return execute_7act_adversary_bout(profile, rt, packet, **merged)

    return _run


__all__ = [
    "AdversarySwarmService",
    "WolandSwarmService",
    "create_adversary_circuit_runner",
    "execute_7act_adversary_bout",
]
