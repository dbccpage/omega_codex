"""Finite checks for the Aleph IR distinction contract.

AuthorityEffect: None.

These functions are the executable form of the current-contract overrides in
``docs/aleph_ir_notes.md``. They do not harvest a corpus, do not score MDL,
and do not select a side of a conflict. A finite check is FINITELY CHECKED.
An integer NMI on a non-degenerate pair list is MEASURED. Nothing here is
PROVED.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass

STATUSES = frozenset({
    "PROVED",
    "FINITELY CHECKED",
    "MEASURED",
    "CONJECTURED",
    "REFUTED",
    "OPEN",
})


def _status(status: str) -> str:
    if status not in STATUSES:
        raise ValueError(f"status must be one claim word, got {status!r}")
    return status


def log2_scaled(n: int) -> int:
    """Q16 integer logarithm used by the ideas_v001 NMI snippet.

    The body is that snippet's arithmetic. It is not a new scale.
    """
    if n <= 1:
        return 0
    k = n.bit_length() - 1
    val = (n << (60 - k)) if k <= 60 else (n >> (k - 60))
    frac = 0
    two = 1 << 61
    for _ in range(17):
        val = (val * val) >> 60
        frac <<= 1
        if val >= two:
            val >>= 1
            frac |= 1
    return (k << 16) + ((frac + 1) >> 1)


@dataclass(frozen=True)
class NmiScore:
    """One NMI evaluation. ``status`` is the only claim word."""

    basis_points: int | None
    marker: str
    status: str

    def __post_init__(self) -> None:
        _status(self.status)
        if self.marker not in ("measured", "degenerate", "unscored"):
            raise ValueError(f"unknown NMI marker: {self.marker!r}")
        if self.marker == "measured":
            if self.status != "MEASURED" or self.basis_points is None:
                raise ValueError("a measured NMI needs MEASURED and a score")
        elif self.basis_points is not None:
            raise ValueError("an unscored NMI does not carry basis points")


def published_pair_lists():
    """The four pair lists printed in ``docs/ideas_v001.md``.

    Returns names and pairs only. The scores are computed by ``integer_nmi``.
    """
    perfect = [("Monoid", 0)] * 4 + [("Filter", 1)] * 4
    collapse = [("Monoid", 0)] * 4 + [("Filter", 0)] * 4
    oversplit = (
        [("Monoid", 0)] * 2 + [("Monoid", 1)] * 2
        + [("Filter", 2)] * 2 + [("Filter", 3)] * 2
    )
    noisy = [("Monoid", 0)] * 5 + [("Filter", 1)] * 4 + [("Filter", 0)] * 1
    return (
        ("perfect", perfect),
        ("collapse", collapse),
        ("oversplit", oversplit),
        ("noisy", noisy),
    )


def ten_filter_pairs():
    """Ten declarations, one gold label, one class."""
    return [("Filter", 1)] * 10


def integer_nmi(pairs) -> NmiScore:
    """Integer NMI in basis points, or an unscored degenerate result.

    A single gold label in a single class is not scored. The ideas_v001
    snippet returned 10000 for that input. This function does not.
    """
    rows = list(pairs)
    n = len(rows)
    if n == 0:
        return NmiScore(None, "unscored", "FINITELY CHECKED")
    gold = Counter(label for label, _class_id in rows)
    classes = Counter(class_id for _label, class_id in rows)
    if len(gold) <= 1 and len(classes) <= 1:
        return NmiScore(None, "degenerate", "FINITELY CHECKED")
    joint = Counter(rows)
    n_log_n = n * log2_scaled(n)
    nh_u = n_log_n - sum(c * log2_scaled(c) for c in gold.values())
    nh_v = n_log_n - sum(c * log2_scaled(c) for c in classes.values())
    nh_uv = n_log_n - sum(c * log2_scaled(c) for c in joint.values())
    denom = nh_u + nh_v
    if denom == 0:
        return NmiScore(None, "unscored", "FINITELY CHECKED")
    n_mi = max(0, (nh_u + nh_v) - nh_uv)
    bps = (2 * n_mi * 10000 + (denom // 2)) // denom
    return NmiScore(min(10000, bps), "measured", "MEASURED")


@dataclass(frozen=True)
class Obstruction:
    """Both sides of one conflict. No selected successor and no selected report."""

    kind: str
    identity: str
    operation: str | None
    left: tuple
    right: tuple
    status: str = "FINITELY CHECKED"

    def __post_init__(self) -> None:
        _status(self.status)
        if self.kind not in ("successor", "report"):
            raise ValueError(f"unknown obstruction kind: {self.kind!r}")


class AdmissionLog:
    """Empty log. Observations append. A conflict keeps every distinct side.

    Digest order and report id are stored with the side that produced them.
    They are not compared, and they do not delete another side.
    """

    def __init__(self) -> None:
        self.successors: dict[tuple, list[tuple]] = {}
        self.reports: dict[str, list[tuple]] = {}
        self.obstructions: list[Obstruction] = []

    def admit_successor(self, src, operation, dst, digest) -> Obstruction | None:
        key = (src, operation)
        bucket = self.successors.setdefault(key, [])
        observed = (dst, digest)
        if observed in bucket:
            return None
        if bucket:
            obstruction = Obstruction(
                "successor", src, operation, bucket[0], observed)
            bucket.append(observed)
            self.obstructions.append(obstruction)
            return obstruction
        bucket.append(observed)
        return None

    def admit_report(self, identity, report_id, occurrence) -> Obstruction | None:
        bucket = self.reports.setdefault(identity, [])
        observed = (report_id, occurrence)
        if observed in bucket:
            return None
        if bucket:
            obstruction = Obstruction(
                "report", identity, None, bucket[0], observed)
            bucket.append(observed)
            self.obstructions.append(obstruction)
            return obstruction
        bucket.append(observed)
        return None

    def successor_results(self, src, operation) -> tuple:
        return tuple(self.successors.get((src, operation), ()))

    def report_results(self, identity) -> tuple:
        return tuple(self.reports.get(identity, ()))

    def chosen_by_smaller_digest(self, src, operation):
        """The rejected repair. This log never returns a side."""
        return None

    def chosen_by_larger_report_id(self, identity):
        """The rejected repair. This log never returns a side."""
        return None


@dataclass(frozen=True)
class Syntax:
    """A de Bruijn expression node. The index is syntax, not a judgment."""

    kind: str
    index: int


def syntax_identity(expr: Syntax) -> tuple:
    return (expr.kind, expr.index)


def occurrence_identity(expr: Syntax, context: tuple) -> tuple:
    return (syntax_identity(expr), tuple(context))


def judgment_identity(expr: Syntax, binder_domain: str) -> tuple:
    """Typing of ``bvar 0``: the shared syntax plus the binder's domain.

    The inferred type of that variable is the binder domain. ``Nat`` and
    ``Bool`` therefore produce two judgments.
    """
    if expr.kind != "bvar":
        raise ValueError(f"judgment_identity is for bvar, got {expr.kind!r}")
    return (syntax_identity(expr), binder_domain, binder_domain)


def nat_and_bool_bodies() -> tuple[Syntax, Syntax]:
    """The bodies of ``fun x : Nat => x`` and ``fun x : Bool => x``."""
    return Syntax("bvar", 0), Syntax("bvar", 0)


@dataclass(frozen=True)
class TransitionOutcome:
    """One examined step. ``unknown`` is not a refusal and not a self-loop."""

    kind: str
    payload: object
    status: str = "FINITELY CHECKED"

    def __post_init__(self) -> None:
        _status(self.status)
        if self.kind not in ("defined", "refused", "unknown"):
            raise ValueError(f"unknown transition kind: {self.kind!r}")
        if self.kind == "unknown" and self.payload is not None:
            raise ValueError("an unknown transition has no payload")


def transition_outcome(table, state, operation) -> TransitionOutcome:
    """Look up one step.

    ``table`` maps ``(state, operation)`` to ``("defined", image)`` or
    ``("refused", reason)``. A missing key is unknown. It is not stored
    as a refusal and it is not rewritten to ``state``.
    """
    key = (state, operation)
    if key not in table:
        return TransitionOutcome("unknown", None)
    kind, payload = table[key]
    if kind == "defined":
        return TransitionOutcome("defined", payload)
    if kind == "refused":
        return TransitionOutcome("refused", payload)
    raise ValueError(f"transition table kind must be defined or refused, got {kind!r}")


@dataclass(frozen=True)
class ConstantObservation:
    class_count: int
    created_first_distinction: bool
    status: str = "FINITELY CHECKED"

    def __post_init__(self) -> None:
        _status(self.status)


def constant_observation_classes(carrier, operations) -> ConstantObservation:
    """Coarsest stable partition when every state reports 0.

    ``operations`` must be total. Missing images are rejected by the
    existing refiner. The class count is that refiner's block count.
    """
    from aleph_ir.domain.refine import refine_partition

    states = list(carrier)
    observation = {state: 0 for state in states}
    refined = refine_partition(
        states, readouts={"O": observation}, transitions=operations)
    count = len(refined.partition)
    return ConstantObservation(count, count > 1)


@dataclass(frozen=True)
class Separation:
    """Minimum continuation length, from an exhaustive word search."""

    length: int | None
    word: tuple
    separated: bool
    status: str = "FINITELY CHECKED"

    def __post_init__(self) -> None:
        _status(self.status)


def _total_tables(carrier, operations) -> dict:
    states = list(carrier)
    present = set(states)
    tables = {}
    for name, mapping in operations.items():
        table = {}
        for state in states:
            if state not in mapping:
                raise ValueError(
                    f"unknown transition {name!r} at {state!r} "
                    "is not a refusal or a self-loop")
            image = mapping[state]
            if image not in present:
                raise ValueError(
                    f"transition {name!r}({state!r}) leaves the carrier")
            table[state] = image
        tables[name] = table
    return tables


def minimum_separating_length(carrier, observation, operations, left, right) -> Separation:
    """Shortest word after which ``left`` and ``right`` report differently.

    The search is the refiner's breadth-first distinguishing word over
    every admitted operation. ``None`` means no admitted word separates them.
    """
    from aleph_ir.domain.refine import (
        block_index,
        distinguishing_word,
        initial_partition_from_readouts,
    )

    states = list(carrier)
    initial = initial_partition_from_readouts(states, {"O": dict(observation)})
    found = distinguishing_word(
        left, right, _total_tables(states, operations), block_index(initial))
    if found is None:
        return Separation(None, (), False)
    word, _left_image, _right_image = found
    return Separation(len(word), tuple(word), True)


def delay_system(depth: int):
    """Two chains that first disagree after exactly ``depth`` steps of ``step``.

    ``stay`` is a total self-map. It does not shorten the separation.
    States are ``L0..L{depth}`` and ``R0..R{depth}``. Every state reports 0
    except ``R{depth}``, which reports 1.
    """
    if not isinstance(depth, int) or isinstance(depth, bool) or depth < 1:
        raise ValueError(f"depth must be an integer >= 1, got {depth!r}")
    left = [f"L{i}" for i in range(depth + 1)]
    right = [f"R{i}" for i in range(depth + 1)]
    carrier = left + right
    step = {}
    stay = {}
    observation = {}
    for index, name in enumerate(left):
        step[name] = left[index + 1] if index < depth else left[depth]
        stay[name] = name
        observation[name] = 0
    for index, name in enumerate(right):
        step[name] = right[index + 1] if index < depth else right[depth]
        stay[name] = name
        observation[name] = 1 if index == depth else 0
    return carrier, observation, {"step": step, "stay": stay}, "L0", "R0"


def constant_pair():
    """Two states, constant report 0, and two total operations."""
    carrier = ["a", "b"]
    observation = {"a": 0, "b": 0}
    operations = {
        "swap": {"a": "b", "b": "a"},
        "stay": {"a": "a", "b": "b"},
    }
    return carrier, observation, operations, "a", "b"
