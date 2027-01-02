"""Bounded finite-QM stage policy over the shared PFP attempt lifecycle.

This owns ordering, not mathematics, transport, storage or billing. The host
port must grade actual candidate bytes using registered independent judges.
No benchmark admission or general finite-QM acceptance is implied.
AuthorityEffect: None.
"""

from dataclasses import dataclass
from typing import Protocol

from omega_engine_pfp.domain.contracts.pfp_runtime import PfpStagePort
from omega_engine_pfp.use_cases.pfp_stages import execute_pfp_stage


GATES = frozenset({"G1_SCHEMA", "G2_COCHAIN", "G3_WITNESS", "G4_COUNTERMODEL", "G5_SCOPE"})


class FiniteQmWorkflowPort(PfpStagePort, Protocol):
    def configure(self, stage_id: str, failure_codes: tuple[str, ...],
                  candidate_sha256: str | None) -> None:
        """Select fresh-context assembly and independent grading on the host.

        Only enumerated failure classes enter repair prompts. For challenge,
        look up the retained accepted candidate by its digest, never by a model
        assertion or a stored verdict. Verify source pins before any dispatch.
        """


@dataclass(frozen=True)
class FiniteQmPolicy:
    max_repairs: int = 2
    max_calls: int = 4

    def __post_init__(self):
        if (type(self.max_repairs) is not int or not 0 <= self.max_repairs <= 2
                or type(self.max_calls) is not int or not 1 <= self.max_calls <= 4):
            raise ValueError("FINITE_QM_CALL_BOUND")


def _digest(value):
    return (type(value) is str and len(value) == 64
            and all(c in "0123456789abcdef" for c in value))


def _failure_codes(result):
    codes = result.get("gate_failures")
    if (type(codes) is not list or not codes or len(codes) > 5
            or any(type(code) is not str or code not in GATES for code in codes)):
        raise ValueError("UNTRUSTED_FINITE_QM_FEEDBACK")
    return tuple(dict.fromkeys(codes))


class RunFiniteQmWorkflowUseCase:
    """Derive, check, at most two repairs, then host-replayed challenge.

    A checked terminal refusal stops without challenge, as specified in P2.
    An accepted candidate without a completed challenge remains residual.
    Challenge receipts must bind the candidate and record both a valid control
    and an actually replayed attack. Model agreement is never acceptance.
    """

    def __init__(self, policy=None):
        self.policy = policy or FiniteQmPolicy()

    def execute(self, port: FiniteQmWorkflowPort):
        records, repairs = [], 0
        stage, codes, candidate = "P1_DERIVE", (), None
        terminal, failure = "PROVIDER_COMPLETED", "CALL_BOUND"
        for number in range(1, self.policy.max_calls + 1):
            port.configure(stage, codes, candidate)
            receipt = execute_pfp_stage(port, number, port.assemble(None),
                                        completed_stages=len(records), max_output_tokens=getattr(port, "max_output_tokens", 3000))
            if receipt is None:  # transport ambiguity already retained/summarized
                return records
            records.append(receipt)
            port.observe(number, receipt)
            result = receipt.data["result"]  # trusted host grade, not a model packet
            status = result["status"]
            if status in ("CHECKER_DEFECT", "INFRASTRUCTURE_ERROR"):
                terminal, failure = status, result["failure_class"]
                break
            if stage == "P4_CHALLENGE":
                if (status == "PROVIDER_COMPLETED" and result.get("schema_valid") is False
                        and result["failure_class"] == "TASK_ENVELOPE"):
                    terminal, failure = "PROVIDER_COMPLETED", "CHALLENGE_INVALID_SCHEMA"
                    break
                probe = result.get("challenge", {})
                if (status == "PROVIDER_COMPLETED" and type(probe) is dict
                        and probe.get("candidate_sha256") == candidate
                        and probe.get("control_replayed") is True
                        and probe.get("attack_replayed") is True
                        and probe.get("valid_control") is False):
                    terminal, failure = "PROVIDER_COMPLETED", "CHALLENGE_INVALID_CONTROL"
                    break
                if (type(probe) is not dict or probe.get("candidate_sha256") != candidate
                        or probe.get("valid_control") is not True
                        or probe.get("attack_replayed") is not True):
                    terminal, failure = "CHECKER_DEFECT", "CHALLENGE_REPLAY_REQUIRED"
                    break
                outcome = probe.get("outcome")
                if outcome == "SURVIVED" and status == "HOST_ACCEPTED":
                    terminal, failure = "HOST_ACCEPTED", "NONE"
                    break
                if outcome != "OBSTRUCTION" or status != "PROVIDER_COMPLETED":
                    terminal, failure = "PROVIDER_COMPLETED", "CHALLENGE_UNRESOLVED"
                    break
            elif status == "TYPED_REFUSAL":
                # An independent checker, not a declaration of UNKNOWN, must
                # have checked the missing-premise/countermodel certificate.
                if result.get("refusal_predicate_checked") is not True:
                    terminal, failure = "CHECKER_DEFECT", "REFUSAL_PREDICATE_REQUIRED"
                else:
                    terminal, failure = "TYPED_REFUSAL", "NONE"
                break
            elif status == "HOST_ACCEPTED":
                candidate = result.get("candidate_sha256")
                if not _digest(candidate):
                    terminal, failure = "CHECKER_DEFECT", "CANDIDATE_BINDING_REQUIRED"
                    break
                stage, codes = "P4_CHALLENGE", ()
                failure = "CHALLENGE_NOT_RUN"
                continue
            elif status != "PROVIDER_COMPLETED":
                terminal, failure = "CHECKER_DEFECT", "INVALID_HOST_RESULT"
                break
            if repairs >= self.policy.max_repairs:
                terminal, failure = "PROVIDER_COMPLETED", "REPAIR_BOUND"
                break
            try:
                codes = _failure_codes(result)
            except ValueError:
                terminal, failure = "CHECKER_DEFECT", "UNTRUSTED_FINITE_QM_FEEDBACK"
                break
            repairs += 1
            stage, candidate = "P3_REPAIR", None
        port.summarize(dict(
            status=terminal, failure_class=failure, stages=len(records), repairs=repairs,
            cost_microusd=sum(r.data["cost_microusd"] for r in records),
            transfer_benefit="UNMEASURED", authority_effect="None"))
        return records
