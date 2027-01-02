"""Public-only participant assembly for the matched finite-cochain study.

All arms receive the same observations, certificate rules, response grammar,
and mathematical checker. Only protocol instructions/history differ.
AuthorityEffect: None.
"""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

from omega_engine_pfp.infrastructure.finite_cochain_protocol import (
    CHECKER_ID, DEFINITION, answer_schema, valid_residuals, validate_task,
)
from omega_engine_pfp.infrastructure.finite_qm_prompt import prepare_finite_qm_turn, render_system_prompt, SLOTS
from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn, PreparedTaskTurn
from omega_engine_pfp.infrastructure.yaml_loading import strict_yaml_load

ROOT = Path(__file__).resolve().parents[2]


RESIDUAL_ADDENDUM = """
In this study version every check also returns value-free predicate residual
tokens for the candidate just checked, in the form
gate:location:field:failed_predicate[:position]. A position is a 0-based index
into the named vector of the supplied carrier. Residuals never contain a value;
they name which of your own equations failed. Thinking before answering is
allowed; only the JSON reply is checked."""


def shared_definition(feedback="codes"):
    if feedback not in ("codes", "residuals"):
        raise ValueError("FEEDBACK_MODE")
    workflow = strict_yaml_load((ROOT / "omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/workflow.yaml").read_text(encoding="utf-8"))
    return DEFINITION + ("" if feedback == "codes" else RESIDUAL_ADDENDUM) + (
        "\nThe check_certificate tool's complete bounded failure guidance is:\n" + json.dumps(
        workflow["repair_guidance"], sort_keys=True, separators=(",", ":")))


def work_unit(task, feedback="codes"):
    validate_task(task)
    source_paths = ("omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs",
                    "omega_engine_pfp/infrastructure/finite_cochain_protocol.py")
    m1 = dict(mining_status="FILLED", carrier="The supplied oriented finite cochain complex.",
        coefficient_ring="Q", assumptions=["Unit edge L1 norm; null observations are unrestricted rationals."],
        source_pins=[dict(path=p, sha256=sha256((ROOT/p).read_bytes()).hexdigest()) for p in source_paths],
        public_input=task)
    m2 = dict(mining_status="FILLED", operations=[dict(catalog_id="runtime_operation:cochain_evaluate",
        inputs=["PromptCellComplex", "EdgeCochain", "PrimalPotential", "DualWitness"],
        output="CochainDisposition", semantic_predicate="Replay candidate primal/dual equations on the supplied carrier.")],
        composition_plan="Check each supplied certificate; compose with exact gauge or countermodel predicates.")
    m3 = dict(mining_status="FILLED", algebraic_relations=["d1*d0=0", "Potentials are modulo constant shifts."],
        rejection_predicates=["Preserve all known observations.", "A declaration of missing data alone proves no ambiguity."],
        negative_control_plan="Replay a valid control and a mathematical mutation on the same carrier.")
    m4 = dict(mining_status="FILLED", certificate_predicates=[
        "Exact primal/dual feasibility and zero duality gap.",
        "Each missing coordinate is either certified coboundary-neutral or separated by two certified completions.",
        "The claim is confined to the supplied finite cochain values."],
        anchors=[dict(language="Rust", path=source_paths[0], symbol="PromptCochainEvaluator::evaluate", execution_status="NOT_RUN")],
        unpaid_imports=["Hilbert/Born/tensor/continuum imports", "General prompt-quality claims"])
    return dict(schema_id="omega.pfp.finite-qm-work-unit.v1", task_id=task["task_id"],
        objective=shared_definition(feedback), selected_catalog_ids=["runtime_operation:cochain_evaluate"],
        operad_slots=dict(zip(SLOTS, (m1, m2, m3, m4))), answer_schema=answer_schema(task), checker_id=CHECKER_ID)


def participant_turn(task, arm, number, *, stage="P1_DERIVE", codes=(), history=(), accepted=None,
                     refusal_disabled=False, residuals=(), feedback="codes"):
    validate_task(task)
    if arm not in ("A", "B", "Bminus") or type(number) is not int or not 1 <= number <= 4:
        raise ValueError("STUDY_TURN_BOUND")
    if residuals and feedback != "residuals":
        raise ValueError("UNTRUSTED_HOST_RESIDUALS")
    unit = work_unit(task, feedback)
    attempt = f"{task['task_id']}:{arm}:{number}"
    if stage == "P4_CHALLENGE":
        if arm != "B" or accepted is None or codes or history:
            raise ValueError("CHALLENGE_CONTEXT")
        schema = answer_schema(task)
        challenge_schema = dict(type="object", additionalProperties=False,
            properties=dict(kind=dict(type="string", enum=["DECOY", "COUNTERMODEL", "UNRESOLVED"]),
                control=schema, attack=schema), required=["kind", "control", "attack"])
        return prepare_task_turn(system="You are an isolated mathematical critic. Return only the requested challenge packet.",
            user=json.dumps(dict(definition=unit["objective"], operad_slots=unit["operad_slots"], accepted_candidate=accepted,
                instruction="Copy the accepted candidate exactly into control. For DECOY, change exactly one rational potential or dual coordinate in attack and keep all other fields equal. The host must accept the control and reject the changed witness mathematically. Alternatively provide a valid COUNTERMODEL whose cochain-value claim contradicts the candidate; an equivalent valid witness is not a counterexample. Use UNRESOLVED if you cannot provide either. No private expected values are available."),
                sort_keys=True, separators=(",", ":")), task_id=task["task_id"], attempt_id=attempt,
            answer_schema=challenge_schema, checker_id=CHECKER_ID)
    if accepted is not None:
        raise ValueError("CANDIDATE_LEAK_IN_DERIVATION")
    if not valid_residuals(residuals) or (residuals and (arm == "A" or not codes)):
        raise ValueError("UNTRUSTED_HOST_RESIDUALS")
    if arm == "A":
        if codes:
            raise ValueError("PLAIN_AGENT_USES_TOOL_HISTORY")
        for row in history:
            if set(row) not in ({"proposal", "tool_result"}, {"proposal", "tool_result", "residuals"}):
                raise ValueError("UNTRUSTED_AGENT_HISTORY")
            if "residuals" in row and not valid_residuals(row["residuals"]):
                raise ValueError("UNTRUSTED_AGENT_HISTORY")
            if row["tool_result"] not in ("ACCEPT", "REFUSAL_ACCEPT") and (
                type(row["tool_result"]) is not list or any(c not in {
                    "G1_SCHEMA", "G2_COCHAIN", "G3_WITNESS", "G4_COUNTERMODEL", "G5_SCOPE"}
                    for c in row["tool_result"])):
                raise ValueError("UNTRUSTED_AGENT_HISTORY")
        return prepare_task_turn(system="You are a mathematical problem-solving agent. Solve the user's finite task. The check_certificate tool is available through the CHECK action; you may revise after its result within four calls. Use FINAL when ending your search. An accepted CHECK already completes the task.",
            user=json.dumps(dict(definition=unit["objective"], operad_slots=unit["operad_slots"],
                tool_history=list(history), calls_remaining=5-number), sort_keys=True, separators=(",", ":")),
            task_id=task["task_id"], attempt_id=attempt, answer_schema=unit["answer_schema"], checker_id=CHECKER_ID)
    # The actual finite-QM compiler supplies the B/B-minus system and stage rules.
    turn = prepare_finite_qm_turn(unit, attempt_id=attempt, stage_id=stage, failure_codes=tuple(codes),
                                  host_residuals=tuple(residuals))
    if arm == "Bminus":
        from dataclasses import replace
        from omega_engine_pfp.domain.contracts.pfp_runtime import PfpPromptTemplate
        from omega_engine_pfp.use_cases.pfp_prompt import PreparePfpTaskTurnUseCase
        extra = "\nABLATION: terminal typed refusal and challenge are disabled. Propose a SOLVED finite certificate. An UNKNOWN proposal is still checked by the same mathematical checker but cannot terminate this arm successfully."
        if refusal_disabled:
            extra += " Your previous UNKNOWN passed the mathematical refusal predicate, but this ablation excludes that terminal; no mathematical check result is being changed."
        # Recompile so the extra system text is input-identity bearing as well.
        system = render_system_prompt(selected_ids=tuple(unit["selected_catalog_ids"])) + extra
        public_case = deepcopy(turn.task.case)
        public_case["context"]["system_prompt_sha256"] = sha256(system.encode()).hexdigest()
        task_prompt = replace(turn.task, case=public_case)
        prompt = PreparePfpTaskTurnUseCase().execute(
            PfpPromptTemplate(system, "[USER PROMPT]", {}), task_prompt, attempt)
        turn = PreparedTaskTurn(task_prompt, prompt, CHECKER_ID)
    return turn
