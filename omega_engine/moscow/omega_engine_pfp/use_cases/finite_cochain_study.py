"""Matched plain checker-agent and combined-ablation policies.

The complete B arm uses RunFiniteQmWorkflowUseCase unchanged. All policies use
the same single-attempt custody lifecycle and mathematical checker port.
AuthorityEffect: None.
"""

from omega_engine_pfp.use_cases.pfp_stages import execute_pfp_stage


class RunPlainCheckerAgentUseCase:
    def execute(self, port):
        records = []
        terminal, failure = "PROVIDER_COMPLETED", "CALL_BOUND"
        for number in range(1, 5):
            port.configure("A_AGENT", (), None)
            receipt = execute_pfp_stage(port, number, port.assemble(None),
                                        completed_stages=len(records), max_output_tokens=getattr(port, "max_output_tokens", 3000))
            if receipt is None:
                return records
            records.append(receipt)
            port.observe(number, receipt)
            result = receipt.data["result"]
            if result["status"] in ("HOST_ACCEPTED", "TYPED_REFUSAL", "CHECKER_DEFECT", "INFRASTRUCTURE_ERROR"):
                terminal, failure = result["status"], result["failure_class"]
                break
            if result.get("action") == "FINAL":
                failure = "AGENT_ENDED_SEARCH"
                break
        port.summarize(dict(status=terminal, failure_class=failure, stages=len(records),
            cost_microusd=sum(r.data["cost_microusd"] for r in records), authority_effect="None"))
        return records


class RunFiniteQmAblationUseCase:
    """B-minus: initial candidate + two repairs, no successful refusal/challenge.

    A valid UNKNOWN is still recognized by the identical mathematical checker.
    Only this procedure's permitted terminals differ. Keep that counterfactual
    mathematical result in the evidence, rather than falsifying a gate failure.
    """

    def execute(self, port):
        records, codes, disabled = [], (), False
        terminal, failure = "PROVIDER_COMPLETED", "REPAIR_BOUND"
        for number in range(1, 4):
            port.refusal_disabled = disabled
            port.configure("P3_REPAIR" if codes else "P1_DERIVE", codes, None)
            receipt = execute_pfp_stage(port, number, port.assemble(None),
                                        completed_stages=len(records), max_output_tokens=getattr(port, "max_output_tokens", 3000))
            if receipt is None:
                return records
            records.append(receipt)
            port.observe(number, receipt)
            result = receipt.data["result"]
            if result["status"] in ("HOST_ACCEPTED", "CHECKER_DEFECT", "INFRASTRUCTURE_ERROR"):
                terminal, failure = result["status"], result["failure_class"]
                break
            disabled = result["status"] == "TYPED_REFUSAL"
            codes = () if disabled else tuple(result["gate_failures"])
            if disabled:
                failure = "REFUSAL_DISABLED"
        port.summarize(dict(status=terminal, failure_class=failure, stages=len(records),
            cost_microusd=sum(r.data["cost_microusd"] for r in records), authority_effect="None"))
        return records
