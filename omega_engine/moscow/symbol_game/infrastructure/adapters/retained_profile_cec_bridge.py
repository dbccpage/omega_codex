"""Retained Primitive Difference to observer-profile CEC bridge.

This module is an isolated, finite reference evaluator.  It does not replace
the Symbol Game router and it does not mint authority.  Its purpose is to make
one boundary precise:

* a retained difference exists before an observer;
* an observer induces a ``ProfileDifference`` and a zero relation;
* only a protected retained difference hidden by that observer is an active
  obstruction; and
* a declared finite controller returns a same-level repair, a typed refusal,
  or a replayable conservative-extension proposal.

No cochain, homology, zeta, or physics interpretation is assumed here.
"""

from __future__ import annotations

from itertools import combinations

from omega_engine_pfp.infrastructure.serialization import CanonicalizationError

from .retained_profile_cec_replay import (
    _exhaustion_replays,
    _oracle_validate_same_level_repair,
    _packet_replays,
    _problem_replays,
    _profiles_by_state,
    _same_level_candidate_replays,
    orbit_transition_congruent,
    validate_same_level_repair,
)
from .retained_profile_cec_types import (
    AUTHORITY_EFFECT_NONE,
    ActiveObstructionV1,
    BridgeError,
    BridgeProblemV1,
    CECChildEvaluationV1,
    CECChildPacketV1,
    ClosurePolicy,
    ConservativeExtensionProposal,
    ConservativeExtensionProposalV1,
    DemandOrbitV1,
    ObserverPresentationV1,
    PrimitiveCarrierV1,
    ProfileDifferenceV1,
    ProfileRowV1,
    RefusalCode,
    RetainedDiffV1,
    RetractionRowV1,
    SameLevelRepair,
    SameLevelRepairCandidateV1,
    SearchExhaustionV1,
    SignatureMapRowV1,
    StateMapRowV1,
    StateRenamingV1,
    TerminalKind,
    TerminalOutcome,
    TransitionRowV1,
    TypedRefusal,
    _authority_is_none,
    _closed_dataclass,
    _map_pair,
    _normalized_pair,
    _oracle_demand_orbits,
    active_obstruction_of_components,
    active_obstructions,
    declared_protected_pairs,
    demand_orbits,
    profile_difference,
    zero_rel_r,
)


def _cec_checks(packet: CECChildPacketV1) -> tuple[tuple[str, bool], ...]:
    parent = packet.parent
    proposal = packet.proposal
    child_problem: BridgeProblemV1 | None = None
    try:
        child_problem = BridgeProblemV1(
            proposal.child_primitive, proposal.child_observer
        )
    except (BridgeError, CanonicalizationError):
        pass
    checks: list[tuple[str, bool]] = []
    checks.append(("exact_packet_type", type(packet) is CECChildPacketV1))
    checks.append(("exact_parent_type", type(parent) is BridgeProblemV1))
    checks.append(
        ("exact_proposal_type", type(proposal) is ConservativeExtensionProposalV1)
    )
    checks.append(("packet_reconstructs", _packet_replays(packet)))
    checks.append(("parent_bound", proposal.parent_problem_id == parent.problem_id))
    checks.append(("child_well_formed", child_problem is not None))
    checks.append(
        (
            "new_ids",
            proposal.child_primitive.carrier_id != parent.primitive.carrier_id
            or proposal.child_observer.signature_id != parent.observer.signature_id,
        )
    )
    checks.append(
        (
            "authority_none",
            all(
                _authority_is_none(value)
                for value in (
                    packet.authority_effect,
                    parent.primitive.authority_effect,
                    parent.observer.authority_effect,
                    proposal.authority_effect,
                    proposal.child_primitive.authority_effect,
                    proposal.child_observer.authority_effect,
                )
            ),
        )
    )

    old_states = parent.primitive.states
    new_states = proposal.child_primitive.states
    state_map = {
        row.old: row.new
        for row in proposal.state_embedding
        if type(row) is StateMapRowV1
    }
    state_back = {
        row.new: row.old
        for row in proposal.state_retraction
        if type(row) is RetractionRowV1
    }
    state_embedding_total = (
        type(proposal.state_embedding) is tuple
        and len(state_map) == len(proposal.state_embedding) == len(old_states)
        and tuple(sorted(state_map)) == tuple(sorted(old_states))
        and len(set(state_map.values())) == len(old_states)
        and all(value in new_states for value in state_map.values())
    )
    state_retraction_total = (
        (
            type(proposal.state_retraction) is tuple
            and len(state_back) == len(proposal.state_retraction) == len(new_states)
            and tuple(sorted(state_back)) == tuple(sorted(new_states))
            and all(value in old_states for value in state_back.values())
            and all(state_back[state_map[old]] == old for old in old_states)
        )
        if state_embedding_total
        else False
    )
    checks.append(("state_embedding", state_embedding_total))
    checks.append(("state_retraction", state_retraction_total))

    old_sig = parent.observer.signature
    new_sig = proposal.child_observer.signature
    sig_map = {
        row.old: row.new
        for row in proposal.signature_embedding
        if type(row) is SignatureMapRowV1
    }
    sig_back = {
        row.new: row.old
        for row in proposal.signature_retraction
        if type(row) is RetractionRowV1
    }
    sig_embedding_total = (
        type(proposal.signature_embedding) is tuple
        and len(sig_map) == len(proposal.signature_embedding) == len(old_sig)
        and tuple(sorted(sig_map)) == tuple(sorted(old_sig))
        and len(set(sig_map.values())) == len(old_sig)
        and all(value in new_sig for value in sig_map.values())
    )
    sig_retraction_total = (
        (
            type(proposal.signature_retraction) is tuple
            and len(sig_back) == len(proposal.signature_retraction) == len(new_sig)
            and tuple(sorted(sig_back)) == tuple(sorted(new_sig))
            and all(value in old_sig for value in sig_back.values())
            and all(sig_back[sig_map[old]] == old for old in old_sig)
        )
        if sig_embedding_total
        else False
    )
    checks.append(("signature_embedding", sig_embedding_total))
    checks.append(("signature_retraction", sig_retraction_total))
    genuinely_new = (
        state_embedding_total
        and sig_embedding_total
        and (
            set(state_map.values()) != set(new_states)
            or set(sig_map.values()) != set(new_sig)
        )
    )
    checks.append(("genuinely_new_structure", genuinely_new))

    if child_problem is None or not state_embedding_total or not sig_retraction_total:
        transition_preserved = retained_preserved = protected_preserved = (
            profiles_preserved
        ) = zero_refines = False
    else:
        child_retained = {
            item.pair for item in child_problem.primitive.retained_differences
        }
        retained_preserved = all(
            _normalized_pair(state_map[item.left], state_map[item.right])
            in child_retained
            for item in parent.primitive.retained_differences
        )
        child_protected = set(declared_protected_pairs(child_problem))
        protected_preserved = all(
            _map_pair(pair, state_map) in child_protected
            for pair in declared_protected_pairs(parent)
        )
        old_profiles = _profiles_by_state(parent.observer.profiles)
        new_profiles = _profiles_by_state(child_problem.observer.profiles)
        profiles_preserved = all(
            tuple(
                sorted(
                    {sig_back[feature] for feature in new_profiles[state_map[state]]}
                )
            )
            == old_profiles[state]
            for state in old_states
        )
        transition_preserved = all(
            child_problem.observer.transition(sig_map[operation], state_map[state])
            == state_map[parent.observer.transition(operation, state)]
            for operation in old_sig
            for state in old_states
        )
        zero_refines = all(
            new_profiles[state_map[left]] != new_profiles[state_map[right]]
            or old_profiles[left] == old_profiles[right]
            for left, right in combinations(old_states, 2)
        )
    checks.append(("retained_preserved", retained_preserved))
    checks.append(("protected_preserved", protected_preserved))
    checks.append(("profiles_project_to_parent", profiles_preserved))
    checks.append(("old_transitions_commute", transition_preserved))
    checks.append(("zero_relation_refines", zero_refines))

    try:
        canonical_orbits = demand_orbits(parent)
    except (BridgeError, CanonicalizationError, TypeError, ValueError):
        canonical_orbits = ()
    orbits_canonical = packet.demand_orbits == canonical_orbits
    checks.append(("demand_orbits_canonical", orbits_canonical))
    expected_orbits = {orbit.orbit_id for orbit in canonical_orbits}
    orbit_ids_exact = (
        type(packet.demand_orbits) is tuple
        and orbits_canonical
        and all(
            type(orbit) is DemandOrbitV1 and orbit.problem_id == parent.problem_id
            for orbit in packet.demand_orbits
        )
        and set(proposal.resolved_orbit_ids) == expected_orbits
        and len(proposal.resolved_orbit_ids) == len(expected_orbits)
    )
    checks.append(("orbit_ids_exact", orbit_ids_exact))
    if child_problem is None or not state_embedding_total:
        resolves = False
    else:
        child_profiles = _profiles_by_state(child_problem.observer.profiles)
        resolves = all(
            child_profiles[state_map[left]] != child_profiles[state_map[right]]
            for orbit in packet.demand_orbits
            for left, right in orbit.members
        )
    checks.append(("all_orbit_members_resolved", resolves))
    return tuple(checks)


def evaluate_cec_child_packet(packet: CECChildPacketV1) -> CECChildEvaluationV1:
    """Independently replay every finite CEC preservation obligation."""

    if type(packet) is not CECChildPacketV1:
        raise BridgeError("CEC evaluator requires an exact CECChildPacketV1")
    try:
        checks = _cec_checks(packet)
        packet_id = packet.packet_id
        proposal_id = packet.proposal.proposal_id
        resolved_orbit_ids = packet.proposal.resolved_orbit_ids
    except Exception as error:
        raise BridgeError("CEC packet replay failed closed") from error
    return CECChildEvaluationV1(
        packet_id=packet_id,
        accepted=all(value for _, value in checks),
        checks=checks,
        proposal_id=proposal_id,
        resolved_orbit_ids=resolved_orbit_ids,
    )


def _oracle_cec_checks(
    packet: CECChildPacketV1,
    _packet_type: type[CECChildPacketV1] = CECChildPacketV1,
    _parent_type: type[BridgeProblemV1] = BridgeProblemV1,
    _proposal_type: type[
        ConservativeExtensionProposalV1
    ] = ConservativeExtensionProposalV1,
    _state_row_type: type[StateMapRowV1] = StateMapRowV1,
    _retraction_row_type: type[RetractionRowV1] = RetractionRowV1,
    _signature_row_type: type[SignatureMapRowV1] = SignatureMapRowV1,
    _demand_orbits: object = _oracle_demand_orbits,
    _declared_pairs: object = declared_protected_pairs,
    _normalize_pair: object = _normalized_pair,
    _map_declared_pair: object = _map_pair,
    _packet_replay: object = _packet_replays,
    _profile_map: object = _profiles_by_state,
) -> tuple[tuple[str, bool], ...]:
    """Admission-local semantic replay independent of the producer checker."""

    if type(packet) is not _packet_type:
        raise BridgeError("admission oracle requires the canonical packet type")
    parent = packet.parent
    proposal = packet.proposal
    if type(parent) is not _parent_type or type(proposal) is not _proposal_type:
        raise BridgeError("admission oracle requires canonical nested types")
    try:
        child = _parent_type(proposal.child_primitive, proposal.child_observer)
        canonical_orbits = _demand_orbits(parent)  # type: ignore[operator]
    except (BridgeError, CanonicalizationError, TypeError, ValueError):
        child = None
        canonical_orbits = ()
    old_states = parent.primitive.states
    new_states = proposal.child_primitive.states
    old_signature = parent.observer.signature
    new_signature = proposal.child_observer.signature
    state_embedding = {
        row.old: row.new
        for row in proposal.state_embedding
        if type(row) is _state_row_type
    }
    state_retraction = {
        row.new: row.old
        for row in proposal.state_retraction
        if type(row) is _retraction_row_type
    }
    signature_embedding = {
        row.old: row.new
        for row in proposal.signature_embedding
        if type(row) is _signature_row_type
    }
    signature_retraction = {
        row.new: row.old
        for row in proposal.signature_retraction
        if type(row) is _retraction_row_type
    }
    state_ok = (
        type(proposal.state_embedding) is tuple
        and type(proposal.state_retraction) is tuple
        and len(state_embedding) == len(proposal.state_embedding) == len(old_states)
        and set(state_embedding) == set(old_states)
        and len(set(state_embedding.values())) == len(old_states)
        and set(state_embedding.values()).issubset(new_states)
        and len(state_retraction) == len(proposal.state_retraction) == len(new_states)
        and set(state_retraction) == set(new_states)
        and set(state_retraction.values()).issubset(old_states)
        and all(
            state_retraction[state_embedding[state]] == state for state in old_states
        )
    )
    signature_ok = (
        type(proposal.signature_embedding) is tuple
        and type(proposal.signature_retraction) is tuple
        and len(signature_embedding)
        == len(proposal.signature_embedding)
        == len(old_signature)
        and set(signature_embedding) == set(old_signature)
        and len(set(signature_embedding.values())) == len(old_signature)
        and set(signature_embedding.values()).issubset(new_signature)
        and len(signature_retraction)
        == len(proposal.signature_retraction)
        == len(new_signature)
        and set(signature_retraction) == set(new_signature)
        and set(signature_retraction.values()).issubset(old_signature)
        and all(
            signature_retraction[signature_embedding[operation]] == operation
            for operation in old_signature
        )
    )
    new_structure = (
        state_ok
        and signature_ok
        and (
            set(state_embedding.values()) != set(new_states)
            or set(signature_embedding.values()) != set(new_signature)
        )
    )
    if child is None or not state_ok or not signature_ok:
        transition_ok = retained_ok = protected_ok = profile_ok = refinement_ok = (
            resolved
        ) = False
    else:
        old_profiles = _profile_map(parent.observer.profiles)  # type: ignore[operator]
        new_profiles = _profile_map(child.observer.profiles)  # type: ignore[operator]
        child_retained = {item.pair for item in child.primitive.retained_differences}
        retained_ok = all(
            _normalize_pair(state_embedding[item.left], state_embedding[item.right])  # type: ignore[operator]
            in child_retained
            for item in parent.primitive.retained_differences
        )
        child_protected = set(_declared_pairs(child))  # type: ignore[operator]
        protected_ok = all(
            _map_declared_pair(pair, state_embedding) in child_protected  # type: ignore[operator]
            for pair in _declared_pairs(parent)  # type: ignore[operator]
        )
        profile_ok = all(
            tuple(
                sorted(
                    {
                        signature_retraction[feature]
                        for feature in new_profiles[state_embedding[state]]
                    }
                )
            )
            == old_profiles[state]
            for state in old_states
        )
        transition_ok = all(
            child.observer.transition(
                signature_embedding[operation], state_embedding[state]
            )
            == state_embedding[parent.observer.transition(operation, state)]
            for operation in old_signature
            for state in old_states
        )
        refinement_ok = all(
            new_profiles[state_embedding[left]] != new_profiles[state_embedding[right]]
            or old_profiles[left] == old_profiles[right]
            for left, right in combinations(old_states, 2)
        )
        resolved = all(
            new_profiles[state_embedding[left]] != new_profiles[state_embedding[right]]
            for orbit in canonical_orbits
            for left, right in orbit.members
        )
    exact_orbits = packet.demand_orbits == canonical_orbits
    expected_orbit_ids = {orbit.orbit_id for orbit in canonical_orbits}
    orbit_ids_ok = (
        exact_orbits
        and set(proposal.resolved_orbit_ids) == expected_orbit_ids
        and len(proposal.resolved_orbit_ids) == len(expected_orbit_ids)
    )
    return (
        ("exact_packet_type", type(packet) is _packet_type),
        ("exact_parent_type", type(parent) is _parent_type),
        ("exact_proposal_type", type(proposal) is _proposal_type),
        ("packet_reconstructs", bool(_packet_replay(packet))),  # type: ignore[operator]
        ("parent_bound", proposal.parent_problem_id == parent.problem_id),
        ("child_well_formed", child is not None),
        (
            "new_ids",
            proposal.child_primitive.carrier_id != parent.primitive.carrier_id
            or proposal.child_observer.signature_id != parent.observer.signature_id,
        ),
        (
            "authority_none",
            all(
                type(value) is str and value == "None"
                for value in (
                    packet.authority_effect,
                    parent.primitive.authority_effect,
                    parent.observer.authority_effect,
                    proposal.authority_effect,
                    proposal.child_primitive.authority_effect,
                    proposal.child_observer.authority_effect,
                )
            ),
        ),
        ("state_embedding", state_ok),
        ("state_retraction", state_ok),
        ("signature_embedding", signature_ok),
        ("signature_retraction", signature_ok),
        ("genuinely_new_structure", new_structure),
        ("retained_preserved", retained_ok),
        ("protected_preserved", protected_ok),
        ("profiles_project_to_parent", profile_ok),
        ("old_transitions_commute", transition_ok),
        ("zero_relation_refines", refinement_ok),
        ("demand_orbits_canonical", exact_orbits),
        ("orbit_ids_exact", orbit_ids_ok),
        ("all_orbit_members_resolved", resolved),
    )


def _replay_cec_child_packet_impl(
    packet: CECChildPacketV1,
    receipt: CECChildEvaluationV1,
    _packet_type: type[CECChildPacketV1] = CECChildPacketV1,
    _receipt_type: type[CECChildEvaluationV1] = CECChildEvaluationV1,
    _producer_evaluate: object = evaluate_cec_child_packet,
    _admission_oracle: object = _oracle_cec_checks,
    _closed: object = _closed_dataclass,
) -> bool:
    """Require an exact receipt to equal a fresh semantic replay."""

    if type(packet) is not _packet_type or type(receipt) is not _receipt_type:
        return False
    if not _closed(packet, _packet_type) or not _closed(  # type: ignore[operator]
        receipt,
        _receipt_type,  # type: ignore[operator]
    ):
        return False
    try:
        expected = _producer_evaluate(packet)  # type: ignore[operator]
        oracle_checks = _admission_oracle(packet)  # type: ignore[operator]
    except (BridgeError, CanonicalizationError, TypeError, ValueError):
        return False
    return (
        receipt == expected
        and receipt.checks == oracle_checks
        and receipt.accepted is all(value for _, value in oracle_checks)
        and receipt.replay_required is True
        and type(receipt.authority_effect) is str
        and receipt.authority_effect == "None"
    )


def _make_replay_entrypoint(implementation: object) -> object:
    def entrypoint(packet: CECChildPacketV1, receipt: CECChildEvaluationV1) -> bool:
        return implementation(packet, receipt)  # type: ignore[operator]

    entrypoint.__name__ = "replay_cec_child_packet"
    entrypoint.__qualname__ = "replay_cec_child_packet"
    return entrypoint


replay_cec_child_packet = _make_replay_entrypoint(_replay_cec_child_packet_impl)


def _terminalize_declared_search_impl(
    problem: BridgeProblemV1,
    same_level: tuple[SameLevelRepairCandidateV1, ...],
    cec_packets: tuple[CECChildPacketV1, ...],
    exhaustion: SearchExhaustionV1,
    _orbit_builder: object = demand_orbits,
    _orbit_oracle: object = _oracle_demand_orbits,
    _same_level_validator: object = validate_same_level_repair,
    _same_level_oracle: object = _oracle_validate_same_level_repair,
    _cec_evaluator: object = evaluate_cec_child_packet,
    _cec_replay: object = replay_cec_child_packet,
    _problem_replay: object = _problem_replays,
    _candidate_replay: object = _same_level_candidate_replays,
    _exhaustion_replay: object = _exhaustion_replays,
    _same_level_result_type: type[SameLevelRepair] = SameLevelRepair,
    _refusal_result_type: type[TypedRefusal] = TypedRefusal,
    _cec_result_type: type[
        ConservativeExtensionProposal
    ] = ConservativeExtensionProposal,
    _no_active_code: RefusalCode = RefusalCode.NO_ACTIVE_OBSTRUCTION,
    _incomplete_code: RefusalCode = RefusalCode.INCOMPLETE_SEARCH_EVIDENCE,
    _no_response_code: RefusalCode = RefusalCode.NO_ADMISSIBLE_RESPONSE,
) -> TerminalOutcome:
    """Total and exclusive controller trichotomy over declared finite inputs."""

    try:
        controller_inputs_valid = (
            _problem_replay(problem)  # type: ignore[operator]
            and type(problem.primitive.authority_effect) is str
            and problem.primitive.authority_effect == "None"
            and type(problem.observer.authority_effect) is str
            and problem.observer.authority_effect == "None"
            and type(same_level) is tuple
            and all(_candidate_replay(item) for item in same_level)  # type: ignore[operator]
            and type(cec_packets) is tuple
            and type(exhaustion) is SearchExhaustionV1
            and _exhaustion_replay(exhaustion)  # type: ignore[operator]
        )
    except Exception:
        controller_inputs_valid = False
    if not controller_inputs_valid:
        return _refusal_result_type(
            _incomplete_code,
            "controller inputs failed exact replay",
        )
    try:
        orbits = _orbit_builder(problem)  # type: ignore[operator]
        oracle_orbits = _orbit_oracle(problem)  # type: ignore[operator]
    except Exception:
        return _refusal_result_type(
            _incomplete_code,
            "demand-orbit construction failed closed",
        )
    if orbits != oracle_orbits:
        return _refusal_result_type(
            _incomplete_code,
            "producer and admission demand orbits disagree",
        )
    if not orbits:
        return _refusal_result_type(
            _no_active_code, "no protected retained observer-zero demand"
        )
    try:
        valid_repairs = tuple(
            sorted(
                {
                    candidate.candidate_id
                    for candidate in same_level
                    if _same_level_validator(problem, candidate, orbits)  # type: ignore[operator]
                    and _same_level_oracle(problem, candidate, orbits)  # type: ignore[operator]
                }
            )
        )
    except Exception:
        return _refusal_result_type(
            _incomplete_code,
            "same-level validation failed closed",
        )
    if valid_repairs:
        return _same_level_result_type(valid_repairs)
    try:
        expected_same_ids = tuple(
            sorted(candidate.candidate_id for candidate in same_level)
        )
        expected_cec_ids = tuple(sorted(packet.packet_id for packet in cec_packets))
    except Exception:
        return _refusal_result_type(
            _incomplete_code,
            "candidate identity replay failed closed",
        )
    same_level_complete = (
        type(exhaustion) is SearchExhaustionV1
        and type(exhaustion.authority_effect) is str
        and exhaustion.authority_effect == "None"
        and exhaustion.same_level_declared_complete is True
        and tuple(sorted(exhaustion.same_level_candidate_ids)) == expected_same_ids
    )
    replayed_extensions: list[tuple[CECChildPacketV1, CECChildEvaluationV1]] = []
    for packet in cec_packets:
        try:
            receipt = _cec_evaluator(packet)  # type: ignore[operator]
            if receipt.accepted and _cec_replay(packet, receipt):  # type: ignore[operator]
                replayed_extensions.append((packet, receipt))
        except Exception:
            continue
    unique_replayed: list[tuple[CECChildPacketV1, CECChildEvaluationV1]] = []
    for packet, receipt in replayed_extensions:
        if not any(packet == prior for prior, _ in unique_replayed):
            unique_replayed.append((packet, receipt))
    accepted_extensions = tuple(receipt for _, receipt in unique_replayed)
    if accepted_extensions and same_level_complete:
        return _cec_result_type(accepted_extensions)
    complete = (
        same_level_complete
        and exhaustion.cec_declared_complete is True
        and tuple(sorted(exhaustion.cec_packet_ids)) == expected_cec_ids
    )
    if complete:
        return _refusal_result_type(
            _no_response_code, "declared finite repair and CEC families exhausted"
        )
    return _refusal_result_type(
        _incomplete_code, "search exhaustion was not replay-complete"
    )


def _make_terminal_entrypoint(implementation: object) -> object:
    def entrypoint(
        problem: BridgeProblemV1,
        same_level: tuple[SameLevelRepairCandidateV1, ...],
        cec_packets: tuple[CECChildPacketV1, ...],
        exhaustion: SearchExhaustionV1,
    ) -> TerminalOutcome:
        return implementation(  # type: ignore[operator]
            problem, same_level, cec_packets, exhaustion
        )

    entrypoint.__name__ = "terminalize_declared_search"
    entrypoint.__qualname__ = "terminalize_declared_search"
    return entrypoint


terminalize_declared_search = _make_terminal_entrypoint(
    _terminalize_declared_search_impl
)


def terminal_kind(outcome: TerminalOutcome) -> TerminalKind:
    """Closed exact-type eliminator used by parity tests and host adapters."""

    if type(outcome) is SameLevelRepair:
        return TerminalKind.SAME_LEVEL_REPAIR
    if type(outcome) is TypedRefusal:
        return TerminalKind.TYPED_REFUSAL
    if type(outcome) is ConservativeExtensionProposal:
        return TerminalKind.CONSERVATIVE_EXTENSION_PROPOSAL
    raise BridgeError("terminal outcome is outside the closed trichotomy")


__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "ActiveObstructionV1",
    "BridgeError",
    "BridgeProblemV1",
    "CECChildEvaluationV1",
    "CECChildPacketV1",
    "ClosurePolicy",
    "ConservativeExtensionProposal",
    "ConservativeExtensionProposalV1",
    "DemandOrbitV1",
    "ObserverPresentationV1",
    "PrimitiveCarrierV1",
    "ProfileDifferenceV1",
    "ProfileRowV1",
    "RefusalCode",
    "RetainedDiffV1",
    "RetractionRowV1",
    "SameLevelRepair",
    "SameLevelRepairCandidateV1",
    "SearchExhaustionV1",
    "SignatureMapRowV1",
    "StateMapRowV1",
    "StateRenamingV1",
    "TerminalKind",
    "TransitionRowV1",
    "TypedRefusal",
    "active_obstruction_of_components",
    "active_obstructions",
    "declared_protected_pairs",
    "demand_orbits",
    "evaluate_cec_child_packet",
    "orbit_transition_congruent",
    "profile_difference",
    "replay_cec_child_packet",
    "terminal_kind",
    "terminalize_declared_search",
    "validate_same_level_repair",
    "zero_rel_r",
]
