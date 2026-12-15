"""Application use case for driving turn lifecycle against sovereign native host. AuthorityEffect: None."""

from __future__ import annotations

import json
from typing import Any, Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.domain.bounded_contexts.governance.immune.danger_gate import (
    Signal1AstMatch,
    Signal2DangerState,
)
from omega_engine_pfp.domain.bounded_contexts.governance.immune.turn_loop_wiring import (
    TurnLoopImmuneCoordinator,
)
from omega_engine_pfp.domain.entities.turn_driver_state import (
    DriverMovePacket,
    EngineTurnStateV1,
    PromptPolicyV1,
)
from omega_engine_pfp.domain.pfp_ingress import strict_json
from omega_engine_pfp.domain.ports.turn_driver_journal import ITurnDriverJournal

# ==============================================================================
# Turn Driver Constants (review table: TURN_DRIVER_CONSTANTS)
# ==============================================================================

ACTION_TURN_DRIVER_NEXT_PROMPT = "turn_driver_next_prompt"
ACTION_TURN_DRIVER_STEP = "turn_driver_step"

STATUS_ACCEPTED = "Accepted"
STATUS_REJECTED_NON_DESCENT = "RejectedNonDescent"
STATUS_REJECTED_MALFORMED = "RejectedMalformed"
STATUS_REJECTED_UNVERIFIED = "RejectedUnverified"

CODE_QUARANTINED = "QUARANTINED"
CODE_MALFORMED_DRIVER_STATE = "MALFORMED_DRIVER_STATE"
CODE_UNEXPECTED_DRIVER_OUTCOME = "UNEXPECTED_DRIVER_OUTCOME"
CODE_INFRASTRUCTURE_FAILURE = "INFRASTRUCTURE_FAILURE"
CODE_TURN_DRIVER_PROMPT_INVALID = "TURN_DRIVER_PROMPT_INVALID"
CODE_TURN_DRIVER_PROMPT_REFUSED = "TURN_DRIVER_PROMPT_REFUSED"
CODE_TURN_DRIVER_PROMPT_OUTCOME_INVALID = "TURN_DRIVER_PROMPT_OUTCOME_INVALID"

MSG_PROMPT_COMPILATION_REFUSED = "Native prompt compilation refused"
MSG_PROMPT_SUCCESS_MUST_BE_OBJECT = "Native prompt success must carry an artifact object"
MSG_MISSING_NEW_STATE_DICT = "Native driver Accepted outcome missing new_state dictionary"

FIELD_CANDIDATE_ID = "candidate_id"
FIELD_REASON = "reason"
FIELD_RATIONALE = "rationale"
FIELD_COMPLEMENT_EFFECTORS = "complement_effectors"

TURN_DRIVER_CONSTANTS: dict[str, Any] = {
    "action_turn_driver_next_prompt": ACTION_TURN_DRIVER_NEXT_PROMPT,
    "action_turn_driver_step": ACTION_TURN_DRIVER_STEP,
    "status_accepted": STATUS_ACCEPTED,
    "status_rejected_non_descent": STATUS_REJECTED_NON_DESCENT,
    "status_rejected_malformed": STATUS_REJECTED_MALFORMED,
    "status_rejected_unverified": STATUS_REJECTED_UNVERIFIED,
    "code_quarantined": CODE_QUARANTINED,
    "code_malformed_driver_state": CODE_MALFORMED_DRIVER_STATE,
    "code_unexpected_driver_outcome": CODE_UNEXPECTED_DRIVER_OUTCOME,
    "code_infrastructure_failure": CODE_INFRASTRUCTURE_FAILURE,
    "code_turn_driver_prompt_invalid": CODE_TURN_DRIVER_PROMPT_INVALID,
    "code_turn_driver_prompt_refused": CODE_TURN_DRIVER_PROMPT_REFUSED,
    "code_turn_driver_prompt_outcome_invalid": CODE_TURN_DRIVER_PROMPT_OUTCOME_INVALID,
}


# ==============================================================================
# Drive Turn Use Case Class
# ==============================================================================


class DriveTurnUseCase:
    """Application use case coordinating prompt compilation and candidate evaluation against sovereign native host."""

    def __init__(
        self,
        host: Any,
        journal: ITurnDriverJournal,
        immune_coordinator: TurnLoopImmuneCoordinator | None = None,
    ) -> None:
        self.host = host
        self.journal = journal
        self.immune_coordinator = immune_coordinator or TurnLoopImmuneCoordinator()

    def compile_next_prompt(
        self, state: EngineTurnStateV1, policy: PromptPolicyV1
    ) -> Result[dict[str, Any], Refusal]:
        """Compile the native driver prompt; retain native refusal evidence."""
        payload = {
            "state": state.to_dict(),
            "policy": policy.to_dict(),
        }
        res = self.host.invoke(ACTION_TURN_DRIVER_NEXT_PROMPT, payload)
        if res.is_err:
            return Err(res.unwrap_err())
        outcome = res.unwrap()
        details = (("native_outcome", json.dumps(outcome, sort_keys=True)),)
        if outcome.get("success") is not True:
            message = outcome.get("error") or MSG_PROMPT_COMPILATION_REFUSED
            code = (
                CODE_TURN_DRIVER_PROMPT_INVALID
                if message.startswith(f"{CODE_TURN_DRIVER_PROMPT_INVALID}:")
                else CODE_TURN_DRIVER_PROMPT_REFUSED
            )
            return Err(Refusal(code=code, message=message, details=details))
        artifact = outcome.get("result")
        if type(artifact) is not dict:
            return Err(
                Refusal(
                    code=CODE_TURN_DRIVER_PROMPT_OUTCOME_INVALID,
                    message=MSG_PROMPT_SUCCESS_MUST_BE_OBJECT,
                    details=details,
                )
            )
        return Ok(artifact)

    def execute_step(
        self,
        state: EngineTurnStateV1,
        candidate: DriverMovePacket,
        signal1_matches: Sequence[Signal1AstMatch] = (),
        signal2_danger: Signal2DangerState | None = None,
        detector_votes: int = 1,
    ) -> Result[tuple[EngineTurnStateV1, str], Refusal]:
        """Evaluates candidate move against immune checkpoints and strict descent invariant.

        On immune quarantine: logs to cemetery and refuses.
        On success: validates state, logs to trace, and returns updated state.
        On non-descent or malformed: logs to cemetery and returns Refusal.
        """
        # Point 1-7: OEEIS Turn-Loop Immune Evaluation
        immune_verdict = self.immune_coordinator.evaluate_candidate_move(
            current_phi1=state.current_phi1,
            proposed_diff=candidate.proposed_diff,
            signal1_matches=signal1_matches,
            signal2_danger=signal2_danger,
            detector_votes=detector_votes,
        )
        if immune_verdict.quarantined:
            cemetery_row = {
                FIELD_CANDIDATE_ID: candidate.candidate_id,
                FIELD_REASON: CODE_QUARANTINED,
                FIELD_RATIONALE: immune_verdict.rationale,
                FIELD_COMPLEMENT_EFFECTORS: immune_verdict.complement_effectors,
            }
            journal_res = self.journal.record_cemetery(cemetery_row)
            if journal_res.is_err:
                return Err(journal_res.unwrap_err())
            return Err(Refusal(code=CODE_QUARANTINED, message=immune_verdict.rationale))

        payload = {
            "state": state.to_dict(),
            "candidate": candidate.to_dict(),
        }
        res = self.host.invoke(ACTION_TURN_DRIVER_STEP, payload)
        if res.is_err:
            return Err(res.unwrap_err())

        outcome = res.unwrap().get("result", {})
        status = outcome.get("status")
        detail = outcome.get("detail", {})

        if status == STATUS_ACCEPTED:
            new_state_dict = detail.get("new_state")
            if not isinstance(new_state_dict, dict):
                return Err(
                    Refusal(
                        code=CODE_MALFORMED_DRIVER_STATE,
                        message=MSG_MISSING_NEW_STATE_DICT,
                        locus="turn_driver_step",
                    )
                )

            # No bool/float/string coercion at the host seam. A stale host must
            # not silently retain the old candidate-declared acceptance path.
            try:
                if set(new_state_dict) != set(state.to_dict()):
                    raise ValueError("HOST_STATE_FIELDS")
                for key in ("round_seq", "current_phi1", "current_gamma2", "open_defect_count", "cemetery_count"):
                    if type(new_state_dict[key]) is not int or not 0 <= new_state_dict[key] <= 2**64 - 1:
                        raise ValueError("HOST_STATE_EXACT_INTEGER_REQUIRED")
                for key in ("open_obligations", "promoted_operands"):
                    if type(new_state_dict[key]) is not list or any(type(x) is not str for x in new_state_dict[key]):
                        raise ValueError("HOST_STATE_LIST_REQUIRED")
                if (type(new_state_dict["specification_digest"]) is not str
                        or any(new_state_dict[key] is not None and type(new_state_dict[key]) is not str
                               for key in ("previous_code", "previous_diff"))):
                    raise ValueError("HOST_STATE_TEXT_REQUIRED")
                new_state = EngineTurnStateV1(**new_state_dict)
            except (KeyError, TypeError, ValueError) as err:
                return Err(
                    Refusal(
                        code=CODE_MALFORMED_DRIVER_STATE,
                        message=f"Native driver returned malformed accepted state: {err}",
                        locus="turn_driver_step",
                    )
                )

            step_row = detail.get("step_row", {})
            try:
                replay = strict_json(step_row["witness"])
                if (type(replay) is not dict or replay.get("profile") != "host-replayed-turn-v1"
                        or replay.get("before") != payload["state"]
                        or replay.get("after") != new_state_dict
                        or replay.get("candidate") != payload["candidate"]
                        or type(replay.get("checker_id")) is not str or not replay["checker_id"].strip()
                        or type(replay.get("receipt_sha256")) is not str
                        or len(replay["receipt_sha256"]) != 64
                        or any(c not in "0123456789abcdef" for c in replay["receipt_sha256"])):
                    raise ValueError("HOST_REPLAY_REQUIRED")
            except (KeyError, TypeError, ValueError):
                journal_res = self.journal.record_cemetery(dict(
                    candidate_id=candidate.candidate_id, round_seq=state.round_seq,
                    rejection_reason="HOST_REPLAY_REQUIRED", attempted_diff=candidate.proposed_diff,
                    phi1_before=state.current_phi1, gamma2_before=state.current_gamma2,
                    phi1_after=state.current_phi1, gamma2_after=state.current_gamma2,
                    metrics_verified=False, authority_effect="None"))
                if journal_res.is_err:
                    return Err(journal_res.unwrap_err())
                return Err(Refusal(code=STATUS_REJECTED_UNVERIFIED, message="HOST_REPLAY_REQUIRED"))
            journal_res = self.journal.record_step(step_row)
            if journal_res.is_err:
                return Err(journal_res.unwrap_err())

            return Ok((new_state, status))

        elif status in (STATUS_REJECTED_NON_DESCENT, STATUS_REJECTED_MALFORMED,
                        STATUS_REJECTED_UNVERIFIED):
            cemetery_row = detail.get("cemetery_row", {})
            refusal_reason = detail.get("refusal_reason", status)

            journal_res = self.journal.record_cemetery(cemetery_row)
            if journal_res.is_err:
                return Err(journal_res.unwrap_err())

            return Err(Refusal(code=status, message=refusal_reason))

        return Err(Refusal(code=CODE_UNEXPECTED_DRIVER_OUTCOME, message=f"Unknown status {status}"))
