"""Carrier types and pure constructors for the retained-profile CEC bridge.

Replay predicates and the two checkers live in sibling modules. This module
does not call them.
"""

from __future__ import annotations

from dataclasses import (
    dataclass,
    fields,
)
from enum import Enum
from itertools import (
    combinations,
    permutations,
)

from omega_engine_pfp.infrastructure.serialization import domain_digest

AUTHORITY_EFFECT_NONE = "None"
BRIDGE_SCHEMA = "omega.symbol-game.retained-profile-cec-bridge.v1"
MAX_AUTOMORPHISM_CARRIER = 8


class BridgeError(ValueError):
    """Raised when bridge evidence is malformed or semantically invalid."""


class ClosurePolicy(str, Enum):
    """Who declares demands; neither policy is derived from collapse."""

    EXPLICIT_PROTECTED_ONLY = "EXPLICIT_PROTECTED_ONLY"
    EXTERNAL_ALL_PAIRS = "EXTERNAL_ALL_PAIRS"


class RefusalCode(str, Enum):
    NO_ACTIVE_OBSTRUCTION = "NO_ACTIVE_OBSTRUCTION"
    INCOMPLETE_SEARCH_EVIDENCE = "INCOMPLETE_SEARCH_EVIDENCE"
    NO_ADMISSIBLE_RESPONSE = "NO_ADMISSIBLE_RESPONSE"


class TerminalKind(str, Enum):
    SAME_LEVEL_REPAIR = "SameLevelRepair"
    TYPED_REFUSAL = "TypedRefusal"
    CONSERVATIVE_EXTENSION_PROPOSAL = "ConservativeExtensionProposal"


Pair = tuple[str, str]
Permutation = tuple[str, ...]


def _exact_str(value: object, label: str) -> str:
    if type(value) is not str or not value:
        raise BridgeError(f"{label} must be a non-empty exact string")
    return value


def _exact_bool(value: object, label: str) -> bool:
    if type(value) is not bool:
        raise BridgeError(f"{label} must be an exact bool")
    return value


def _authority_is_none(value: object) -> bool:
    return type(value) is str and value == "None"


def _require_authority_none(value: object) -> None:
    if not _authority_is_none(value):
        raise BridgeError("the bridge cannot mint authority")


def _exact_string_tuple(value: object, label: str) -> tuple[str, ...]:
    if type(value) is not tuple or any(
        type(item) is not str or not item for item in value
    ):
        raise BridgeError(f"{label} must be a tuple of non-empty exact strings")
    if len(value) != len(set(value)):
        raise BridgeError(f"{label} must not contain duplicates")
    return value


def _normalized_pair(left: str, right: str) -> Pair:
    _exact_str(left, "pair.left")
    _exact_str(right, "pair.right")
    if left == right:
        raise BridgeError("a retained or protected pair must contain two states")
    return (left, right) if left < right else (right, left)


def _exact_pair(value: object, label: str) -> Pair:
    if type(value) is not tuple or len(value) != 2:
        raise BridgeError(f"{label} must be an exact two-item tuple")
    left, right = value
    if type(left) is not str or type(right) is not str:
        raise BridgeError(f"{label} members must be exact strings")
    pair = _normalized_pair(left, right)
    if pair != value:
        raise BridgeError(f"{label} must be in canonical order")
    return pair


def _pair_tuple(value: object, label: str) -> tuple[Pair, ...]:
    if type(value) is not tuple:
        raise BridgeError(f"{label} must be an exact tuple")
    pairs = tuple(
        _exact_pair(pair, f"{label}[{index}]") for index, pair in enumerate(value)
    )
    if pairs != tuple(sorted(set(pairs))):
        raise BridgeError(f"{label} must be unique and lexicographically ordered")
    return pairs


def _closed_dataclass(value: object, expected_type: type[object]) -> bool:
    if type(value) is not expected_type:
        return False
    declared = {field.name for field in fields(expected_type)}
    state = getattr(value, "__dict__", None)
    return state is None or (type(state) is dict and set(state) == declared)


@dataclass(frozen=True, slots=True)
class RetainedDiffV1:
    """A pre-observer distinction with a replay-addressable witness."""

    left: str
    right: str
    witness_id: str

    def __post_init__(self) -> None:
        pair = _normalized_pair(self.left, self.right)
        if pair != (self.left, self.right):
            raise BridgeError("RetainedDiffV1 endpoints must be canonical")
        _exact_str(self.witness_id, "RetainedDiffV1.witness_id")

    @property
    def pair(self) -> Pair:
        return (self.left, self.right)


@dataclass(frozen=True, slots=True)
class PrimitiveCarrierV1:
    """The carrier and retained differences that precede observation."""

    carrier_id: str
    states: tuple[str, ...]
    retained_differences: tuple[RetainedDiffV1, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_str(self.carrier_id, "PrimitiveCarrierV1.carrier_id")
        states = _exact_string_tuple(self.states, "PrimitiveCarrierV1.states")
        if type(self.retained_differences) is not tuple:
            raise BridgeError("retained_differences must be an exact tuple")
        pairs: list[Pair] = []
        for item in self.retained_differences:
            if (
                type(item) is not RetainedDiffV1
                or item.left not in states
                or item.right not in states
            ):
                raise BridgeError(
                    "retained differences must be exact and carrier-scoped"
                )
            pairs.append(item.pair)
        if pairs != sorted(set(pairs)):
            raise BridgeError("retained differences must be unique and ordered")
        _require_authority_none(self.authority_effect)

    @property
    def primitive_id(self) -> str:
        return domain_digest("omega.symbol-game.primitive-carrier.v1", self)


@dataclass(frozen=True, slots=True)
class ProfileRowV1:
    state: str
    features: tuple[str, ...]

    def __post_init__(self) -> None:
        _exact_str(self.state, "ProfileRowV1.state")
        features = _exact_string_tuple(self.features, "ProfileRowV1.features")
        if features != tuple(sorted(features)):
            raise BridgeError("profile features must be sorted")


@dataclass(frozen=True, slots=True)
class TransitionRowV1:
    operation: str
    state: str
    result: str

    def __post_init__(self) -> None:
        _exact_str(self.operation, "TransitionRowV1.operation")
        _exact_str(self.state, "TransitionRowV1.state")
        _exact_str(self.result, "TransitionRowV1.result")


@dataclass(frozen=True, slots=True)
class ObserverPresentationV1:
    """A finite observer layered over a primitive carrier."""

    primitive_id: str
    signature_id: str
    signature: tuple[str, ...]
    profiles: tuple[ProfileRowV1, ...]
    transitions: tuple[TransitionRowV1, ...]
    protected_pairs: tuple[Pair, ...]
    closure_policy: ClosurePolicy = ClosurePolicy.EXPLICIT_PROTECTED_ONLY
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_str(self.primitive_id, "ObserverPresentationV1.primitive_id")
        _exact_str(self.signature_id, "ObserverPresentationV1.signature_id")
        signature = _exact_string_tuple(
            self.signature, "ObserverPresentationV1.signature"
        )
        if type(self.profiles) is not tuple or not self.profiles:
            raise BridgeError("profiles must be a non-empty exact tuple")
        states: list[str] = []
        for row in self.profiles:
            if type(row) is not ProfileRowV1:
                raise BridgeError("profiles must contain exact ProfileRowV1 values")
            if any(feature not in signature for feature in row.features):
                raise BridgeError("profile feature is outside the signature")
            states.append(row.state)
        if states != sorted(set(states)):
            raise BridgeError("profile rows must cover unique states in sorted order")
        if type(self.transitions) is not tuple or any(
            type(row) is not TransitionRowV1 for row in self.transitions
        ):
            raise BridgeError("transitions must contain exact TransitionRowV1 values")
        transition_keys = [(row.operation, row.state) for row in self.transitions]
        expected_keys = sorted(
            (operation, state) for operation in signature for state in states
        )
        if transition_keys != expected_keys:
            raise BridgeError(
                "transitions must be a sorted total signature action table"
            )
        if any(row.result not in states for row in self.transitions):
            raise BridgeError("transition result is outside the observer carrier")
        protected = _pair_tuple(self.protected_pairs, "protected_pairs")
        if any(left not in states or right not in states for left, right in protected):
            raise BridgeError("protected pair is outside the observer carrier")
        if type(self.closure_policy) is not ClosurePolicy:
            raise BridgeError("closure_policy must be an exact ClosurePolicy")
        _require_authority_none(self.authority_effect)

    @property
    def presentation_id(self) -> str:
        return domain_digest("omega.symbol-game.observer-presentation.v1", self)

    def profile(self, state: str) -> tuple[str, ...]:
        for row in self.profiles:
            if row.state == state:
                return row.features
        raise BridgeError(f"unknown profile state: {state}")

    def transition(self, operation: str, state: str) -> str:
        for row in self.transitions:
            if row.operation == operation and row.state == state:
                return row.result
        raise BridgeError(f"unknown transition: {operation} on {state}")


@dataclass(frozen=True, slots=True)
class BridgeProblemV1:
    primitive: PrimitiveCarrierV1
    observer: ObserverPresentationV1

    def __post_init__(self) -> None:
        if (
            type(self.primitive) is not PrimitiveCarrierV1
            or type(self.observer) is not ObserverPresentationV1
        ):
            raise BridgeError(
                "BridgeProblemV1 requires exact primitive and observer values"
            )
        if self.observer.primitive_id != self.primitive.primitive_id:
            raise BridgeError("observer does not bind the primitive carrier")
        if tuple(row.state for row in self.observer.profiles) != tuple(
            sorted(self.primitive.states)
        ):
            raise BridgeError(
                "observer profiles must cover the primitive carrier exactly"
            )

    @property
    def problem_id(self) -> str:
        return domain_digest("omega.symbol-game.retained-profile-problem.v1", self)


@dataclass(frozen=True, slots=True)
class ProfileDifferenceV1:
    """Observer-relative symmetric difference; never the root Primitive Difference."""

    pair: Pair
    left_only: tuple[str, ...]
    right_only: tuple[str, ...]

    def __post_init__(self) -> None:
        _exact_pair(self.pair, "ProfileDifferenceV1.pair")
        left = _exact_string_tuple(self.left_only, "ProfileDifferenceV1.left_only")
        right = _exact_string_tuple(self.right_only, "ProfileDifferenceV1.right_only")
        if left != tuple(sorted(left)) or right != tuple(sorted(right)):
            raise BridgeError("profile-difference features must be sorted")
        if set(left).intersection(right):
            raise BridgeError("profile-difference sides must be disjoint")

    @property
    def is_zero(self) -> bool:
        return not self.left_only and not self.right_only


def profile_difference(problem: BridgeProblemV1, pair: Pair) -> ProfileDifferenceV1:
    pair = _exact_pair(pair, "profile_difference.pair")
    if (
        pair[0] not in problem.primitive.states
        or pair[1] not in problem.primitive.states
    ):
        raise BridgeError("profile difference pair is outside the primitive carrier")
    left = set(problem.observer.profile(pair[0]))
    right = set(problem.observer.profile(pair[1]))
    return ProfileDifferenceV1(
        pair=pair,
        left_only=tuple(sorted(left - right)),
        right_only=tuple(sorted(right - left)),
    )


def zero_rel_r(problem: BridgeProblemV1, pair: Pair) -> bool:
    """The observer-induced zero relation."""

    return profile_difference(problem, pair).is_zero


def _retained(problem: BridgeProblemV1, pair: Pair) -> RetainedDiffV1 | None:
    for retained in problem.primitive.retained_differences:
        if retained.pair == pair:
            return retained
    return None


def declared_protected_pairs(problem: BridgeProblemV1) -> tuple[Pair, ...]:
    """Return policy-declared demands, never demands inferred from collapse alone."""

    if problem.observer.closure_policy is ClosurePolicy.EXPLICIT_PROTECTED_ONLY:
        return problem.observer.protected_pairs
    return tuple(combinations(problem.primitive.states, 2))


@dataclass(frozen=True, slots=True)
class ActiveObstructionV1:
    problem_id: str
    pair: Pair
    retained_witness_id: str
    profile_difference: ProfileDifferenceV1
    protected_by: str
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_str(self.problem_id, "ActiveObstructionV1.problem_id")
        pair = _exact_pair(self.pair, "ActiveObstructionV1.pair")
        _exact_str(
            self.retained_witness_id,
            "ActiveObstructionV1.retained_witness_id",
        )
        if (
            type(self.profile_difference) is not ProfileDifferenceV1
            or self.profile_difference.pair != pair
        ):
            raise BridgeError("active obstruction has a mismatched profile difference")
        _exact_str(self.protected_by, "ActiveObstructionV1.protected_by")
        _require_authority_none(self.authority_effect)

    @property
    def obstruction_id(self) -> str:
        return domain_digest("omega.symbol-game.active-obstruction.v1", self)


def active_obstruction_of_components(
    problem: BridgeProblemV1, pair: Pair
) -> ActiveObstructionV1 | None:
    """Replay ``RetainedDiff ∧ ZeroRel_r ∧ Protected → ActiveObstruction_r``."""

    pair = _exact_pair(pair, "active_obstruction.pair")
    retained = _retained(problem, pair)
    if retained is None or not zero_rel_r(problem, pair):
        return None
    declared = declared_protected_pairs(problem)
    if pair not in declared:
        return None
    protected_by = (
        "explicit-protected-pair"
        if pair in problem.observer.protected_pairs
        else "external-all-pairs-closure-policy"
    )
    return ActiveObstructionV1(
        problem_id=problem.problem_id,
        pair=pair,
        retained_witness_id=retained.witness_id,
        profile_difference=profile_difference(problem, pair),
        protected_by=protected_by,
    )


def active_obstructions(problem: BridgeProblemV1) -> tuple[ActiveObstructionV1, ...]:
    result = []
    for pair in declared_protected_pairs(problem):
        obstruction = active_obstruction_of_components(problem, pair)
        if obstruction is not None:
            result.append(obstruction)
    return tuple(result)


def _map_pair(pair: Pair, mapping: dict[str, str]) -> Pair:
    return _normalized_pair(mapping[pair[0]], mapping[pair[1]])


def _automorphisms(problem: BridgeProblemV1) -> tuple[Permutation, ...]:
    """Enumerate exact state automorphisms of the declared finite problem."""

    states = problem.primitive.states
    if len(states) > MAX_AUTOMORPHISM_CARRIER:
        raise BridgeError("automorphism enumeration budget exceeded")
    retained = {item.pair for item in problem.primitive.retained_differences}
    protected = set(problem.observer.protected_pairs)
    profiles = {row.state: row.features for row in problem.observer.profiles}
    accepted: list[Permutation] = []
    for image in permutations(states):
        mapping = dict(zip(states, image, strict=True))
        if {_map_pair(pair, mapping) for pair in retained} != retained:
            continue
        if {_map_pair(pair, mapping) for pair in protected} != protected:
            continue
        if any(profiles[mapping[state]] != profiles[state] for state in states):
            continue
        if any(
            mapping[problem.observer.transition(operation, state)]
            != problem.observer.transition(operation, mapping[state])
            for operation in problem.observer.signature
            for state in states
        ):
            continue
        accepted.append(tuple(image))
    return tuple(accepted)


@dataclass(frozen=True, slots=True)
class DemandOrbitV1:
    """A demand is the full automorphism orbit, never a chosen least pair."""

    problem_id: str
    members: tuple[Pair, ...]
    transports: tuple[Permutation, ...]

    def __post_init__(self) -> None:
        _exact_str(self.problem_id, "DemandOrbitV1.problem_id")
        members = _pair_tuple(self.members, "DemandOrbitV1.members")
        if not members:
            raise BridgeError("a demand orbit must contain at least one pair")
        if type(self.transports) is not tuple or not self.transports:
            raise BridgeError("a demand orbit must carry transport permutations")
        widths: set[int] = set()
        for index, transport in enumerate(self.transports):
            values = _exact_string_tuple(
                transport, f"DemandOrbitV1.transports[{index}]"
            )
            widths.add(len(values))
        if len(widths) != 1 or self.transports != tuple(sorted(set(self.transports))):
            raise BridgeError("demand orbit transports must be unique and uniform")

    @property
    def orbit_id(self) -> str:
        return domain_digest("omega.symbol-game.demand-orbit.v1", self)


def demand_orbits(problem: BridgeProblemV1) -> tuple[DemandOrbitV1, ...]:
    demands = tuple(obstruction.pair for obstruction in active_obstructions(problem))
    automorphisms = _automorphisms(problem)
    states = problem.primitive.states
    unseen = set(demands)
    result: list[DemandOrbitV1] = []
    while unseen:
        seed = min(unseen)  # ordering only; the returned value retains the whole orbit
        members: set[Pair] = set()
        transports: list[Permutation] = []
        for image in automorphisms:
            mapping = dict(zip(states, image, strict=True))
            mapped = _map_pair(seed, mapping)
            if mapped in demands:
                members.add(mapped)
                transports.append(image)
        if not members:
            raise BridgeError("automorphism orbit construction failed")
        ordered_members = tuple(sorted(members))
        unseen.difference_update(members)
        result.append(
            DemandOrbitV1(
                problem_id=problem.problem_id,
                members=ordered_members,
                transports=tuple(sorted(set(transports))),
            )
        )
    return tuple(sorted(result, key=lambda orbit: orbit.orbit_id))


def _oracle_demand_orbits(
    problem: BridgeProblemV1,
    _problem_type: type[BridgeProblemV1] = BridgeProblemV1,
    _closure_type: type[ClosurePolicy] = ClosurePolicy,
    _orbit_type: type[DemandOrbitV1] = DemandOrbitV1,
    _permutations: object = permutations,
    _combinations: object = combinations,
) -> tuple[DemandOrbitV1, ...]:
    """Second finite orbit construction with no shared semantic helpers."""

    if type(problem) is not _problem_type:
        raise BridgeError("orbit oracle requires an exact bridge problem")
    primitive = problem.primitive
    observer = problem.observer
    states = primitive.states
    if (
        type(states) is not tuple
        or len(states) > 8
        or type(observer.closure_policy) is not _closure_type
    ):
        raise BridgeError("orbit oracle rejected the declared carrier")
    profiles = {row.state: row.features for row in observer.profiles}
    retained = {(item.left, item.right) for item in primitive.retained_differences}
    explicit = set(observer.protected_pairs)
    if observer.closure_policy.value == "EXPLICIT_PROTECTED_ONLY":
        protected = explicit
    elif observer.closure_policy.value == "EXTERNAL_ALL_PAIRS":
        protected = set(_combinations(states, 2))  # type: ignore[operator]
    else:
        raise BridgeError("orbit oracle rejected the closure policy")
    demands = tuple(
        sorted(
            pair
            for pair in protected
            if pair in retained and profiles[pair[0]] == profiles[pair[1]]
        )
    )

    def mapped_pair(pair: Pair, mapping: dict[str, str]) -> Pair:
        left = mapping[pair[0]]
        right = mapping[pair[1]]
        return (left, right) if left < right else (right, left)

    automorphisms: list[Permutation] = []
    for image in _permutations(states):  # type: ignore[operator]
        mapping = dict(zip(states, image, strict=True))
        if {mapped_pair(pair, mapping) for pair in retained} != retained:
            continue
        if {mapped_pair(pair, mapping) for pair in explicit} != explicit:
            continue
        if any(profiles[mapping[state]] != profiles[state] for state in states):
            continue
        if any(
            mapping[observer.transition(operation, state)]
            != observer.transition(operation, mapping[state])
            for operation in observer.signature
            for state in states
        ):
            continue
        automorphisms.append(tuple(image))

    unseen = set(demands)
    result: list[DemandOrbitV1] = []
    while unseen:
        seed = min(unseen)
        members: set[Pair] = set()
        transports: list[Permutation] = []
        for image in automorphisms:
            mapping = dict(zip(states, image, strict=True))
            mapped = mapped_pair(seed, mapping)
            if mapped in demands:
                members.add(mapped)
                transports.append(image)
        if not members:
            raise BridgeError("orbit oracle found no transport for a demand")
        unseen.difference_update(members)
        result.append(
            _orbit_type(
                problem.problem_id,
                tuple(sorted(members)),
                tuple(sorted(set(transports))),
            )
        )
    return tuple(sorted(result, key=lambda orbit: orbit.orbit_id))


@dataclass(frozen=True, slots=True)
class StateRenamingV1:
    source_problem_id: str
    target_problem_id: str
    source_states: tuple[str, ...]
    target_states: tuple[str, ...]
    image: tuple[str, ...]

    def __post_init__(self) -> None:
        _exact_str(self.source_problem_id, "StateRenamingV1.source_problem_id")
        _exact_str(self.target_problem_id, "StateRenamingV1.target_problem_id")
        source = _exact_string_tuple(
            self.source_states, "StateRenamingV1.source_states"
        )
        target = _exact_string_tuple(
            self.target_states, "StateRenamingV1.target_states"
        )
        image = _exact_string_tuple(self.image, "StateRenamingV1.image")
        if len(source) != len(target) or set(image) != set(target):
            raise BridgeError("state renaming must be a carrier bijection")

    def mapping(self) -> dict[str, str]:
        return dict(zip(self.source_states, self.image, strict=True))

@dataclass(frozen=True, slots=True)
class SameLevelRepairCandidateV1:
    problem_id: str
    carrier_id: str
    signature_id: str
    profiles: tuple[ProfileRowV1, ...]
    resolved_orbit_ids: tuple[str, ...]
    producer_id: str
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_str(self.problem_id, "SameLevelRepairCandidateV1.problem_id")
        _exact_str(self.carrier_id, "SameLevelRepairCandidateV1.carrier_id")
        _exact_str(self.signature_id, "SameLevelRepairCandidateV1.signature_id")
        _exact_str(self.producer_id, "SameLevelRepairCandidateV1.producer_id")
        if type(self.profiles) is not tuple or any(
            type(row) is not ProfileRowV1 for row in self.profiles
        ):
            raise BridgeError("same-level profiles must be exact ProfileRowV1 values")
        _exact_string_tuple(
            self.resolved_orbit_ids,
            "SameLevelRepairCandidateV1.resolved_orbit_ids",
        )
        _require_authority_none(self.authority_effect)

    @property
    def candidate_id(self) -> str:
        return domain_digest("omega.symbol-game.same-level-repair.v1", self)


@dataclass(frozen=True, slots=True)
class SameLevelRepair:
    candidate_ids: tuple[str, ...]
    kind: TerminalKind = TerminalKind.SAME_LEVEL_REPAIR
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(
        self,
        _terminal_type: type[TerminalKind] = TerminalKind,
    ) -> None:
        candidate_ids = _exact_string_tuple(
            self.candidate_ids, "SameLevelRepair.candidate_ids"
        )
        if not candidate_ids:
            raise BridgeError("same-level terminal result requires a candidate")
        if (
            type(self.kind) is not _terminal_type
            or self.kind is not _terminal_type.SAME_LEVEL_REPAIR
        ):
            raise BridgeError("same-level result has the wrong terminal kind")
        _require_authority_none(self.authority_effect)


@dataclass(frozen=True, slots=True)
class TypedRefusal:
    code: RefusalCode
    detail: str
    kind: TerminalKind = TerminalKind.TYPED_REFUSAL
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(
        self,
        _refusal_code_type: type[RefusalCode] = RefusalCode,
        _terminal_type: type[TerminalKind] = TerminalKind,
    ) -> None:
        if type(self.code) is not _refusal_code_type:
            raise BridgeError("TypedRefusal.code must be an exact RefusalCode")
        _exact_str(self.detail, "TypedRefusal.detail")
        if (
            type(self.kind) is not _terminal_type
            or self.kind is not _terminal_type.TYPED_REFUSAL
        ):
            raise BridgeError("typed refusal has the wrong terminal kind")
        _require_authority_none(self.authority_effect)


@dataclass(frozen=True, slots=True)
class SignatureMapRowV1:
    old: str
    new: str

    def __post_init__(self) -> None:
        _exact_str(self.old, "SignatureMapRowV1.old")
        _exact_str(self.new, "SignatureMapRowV1.new")


@dataclass(frozen=True, slots=True)
class RetractionRowV1:
    new: str
    old: str

    def __post_init__(self) -> None:
        _exact_str(self.new, "RetractionRowV1.new")
        _exact_str(self.old, "RetractionRowV1.old")


@dataclass(frozen=True, slots=True)
class StateMapRowV1:
    old: str
    new: str

    def __post_init__(self) -> None:
        _exact_str(self.old, "StateMapRowV1.old")
        _exact_str(self.new, "StateMapRowV1.new")


@dataclass(frozen=True, slots=True)
class ConservativeExtensionProposalV1:
    """A child presentation plus exact finite preservation tables."""

    parent_problem_id: str
    child_primitive: PrimitiveCarrierV1
    child_observer: ObserverPresentationV1
    state_embedding: tuple[StateMapRowV1, ...]
    state_retraction: tuple[RetractionRowV1, ...]
    signature_embedding: tuple[SignatureMapRowV1, ...]
    signature_retraction: tuple[RetractionRowV1, ...]
    resolved_orbit_ids: tuple[str, ...]
    producer_id: str
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_str(
            self.parent_problem_id,
            "ConservativeExtensionProposalV1.parent_problem_id",
        )
        if (
            type(self.child_primitive) is not PrimitiveCarrierV1
            or type(self.child_observer) is not ObserverPresentationV1
        ):
            raise BridgeError("CEC child values must have exact bridge types")
        for value, row_type, label in (
            (self.state_embedding, StateMapRowV1, "state_embedding"),
            (self.state_retraction, RetractionRowV1, "state_retraction"),
            (self.signature_embedding, SignatureMapRowV1, "signature_embedding"),
            (self.signature_retraction, RetractionRowV1, "signature_retraction"),
        ):
            if type(value) is not tuple or any(
                type(row) is not row_type for row in value
            ):
                raise BridgeError(f"{label} has a noncanonical row")
        _exact_string_tuple(
            self.resolved_orbit_ids,
            "ConservativeExtensionProposalV1.resolved_orbit_ids",
        )
        _exact_str(self.producer_id, "ConservativeExtensionProposalV1.producer_id")
        _require_authority_none(self.authority_effect)

    @property
    def proposal_id(self) -> str:
        return domain_digest(
            "omega.symbol-game.conservative-extension-proposal.v1", self
        )


@dataclass(frozen=True, slots=True)
class CECChildPacketV1:
    parent: BridgeProblemV1
    demand_orbits: tuple[DemandOrbitV1, ...]
    proposal: ConservativeExtensionProposalV1
    parent_event_id: str | None = None
    schema_version: str = BRIDGE_SCHEMA
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if type(self.parent) is not BridgeProblemV1:
            raise BridgeError("CEC parent must be an exact BridgeProblemV1")
        if type(self.demand_orbits) is not tuple or any(
            type(orbit) is not DemandOrbitV1 for orbit in self.demand_orbits
        ):
            raise BridgeError("CEC demand orbits must be exact DemandOrbitV1 values")
        if type(self.proposal) is not ConservativeExtensionProposalV1:
            raise BridgeError("CEC proposal has the wrong runtime type")
        if self.parent_event_id is not None:
            _exact_str(self.parent_event_id, "CECChildPacketV1.parent_event_id")
        if self.schema_version != BRIDGE_SCHEMA:
            raise BridgeError("CEC child packet schema is unsupported")
        _require_authority_none(self.authority_effect)

    @property
    def packet_id(self) -> str:
        return domain_digest("omega.symbol-game.cec-child-packet.v1", self)


@dataclass(frozen=True, slots=True)
class CECChildEvaluationV1:
    packet_id: str
    accepted: bool
    checks: tuple[tuple[str, bool], ...]
    proposal_id: str
    resolved_orbit_ids: tuple[str, ...]
    replay_required: bool = True
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_str(self.packet_id, "CECChildEvaluationV1.packet_id")
        _exact_bool(self.accepted, "CECChildEvaluationV1.accepted")
        if type(self.checks) is not tuple or any(
            type(row) is not tuple
            or len(row) != 2
            or type(row[0]) is not str
            or type(row[1]) is not bool
            for row in self.checks
        ):
            raise BridgeError("CEC evaluation checks are not canonical")
        _exact_str(self.proposal_id, "CECChildEvaluationV1.proposal_id")
        _exact_string_tuple(
            self.resolved_orbit_ids,
            "CECChildEvaluationV1.resolved_orbit_ids",
        )
        if self.replay_required is not True:
            raise BridgeError("CEC evaluation must require replay")
        _require_authority_none(self.authority_effect)

    @property
    def receipt_id(self) -> str:
        return domain_digest("omega.symbol-game.cec-child-evaluation.v1", self)


@dataclass(frozen=True, slots=True)
class ConservativeExtensionProposal:
    evaluations: tuple[CECChildEvaluationV1, ...]
    kind: TerminalKind = TerminalKind.CONSERVATIVE_EXTENSION_PROPOSAL
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(
        self,
        _terminal_type: type[TerminalKind] = TerminalKind,
    ) -> None:
        if (
            type(self.evaluations) is not tuple
            or not self.evaluations
            or any(
                type(receipt) is not CECChildEvaluationV1 or not receipt.accepted
                for receipt in self.evaluations
            )
        ):
            raise BridgeError("CEC terminal result requires accepted exact evaluations")
        if (
            type(self.kind) is not _terminal_type
            or self.kind is not _terminal_type.CONSERVATIVE_EXTENSION_PROPOSAL
        ):
            raise BridgeError("CEC result has the wrong terminal kind")
        _require_authority_none(self.authority_effect)


@dataclass(frozen=True, slots=True)
class SearchExhaustionV1:
    same_level_declared_complete: bool
    cec_declared_complete: bool
    same_level_candidate_ids: tuple[str, ...]
    cec_packet_ids: tuple[str, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _exact_bool(self.same_level_declared_complete, "same_level_declared_complete")
        _exact_bool(self.cec_declared_complete, "cec_declared_complete")
        _exact_string_tuple(
            self.same_level_candidate_ids,
            "SearchExhaustionV1.same_level_candidate_ids",
        )
        _exact_string_tuple(self.cec_packet_ids, "SearchExhaustionV1.cec_packet_ids")
        _require_authority_none(self.authority_effect)


TerminalOutcome = SameLevelRepair | TypedRefusal | ConservativeExtensionProposal
