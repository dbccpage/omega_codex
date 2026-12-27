"""Fiber of a forget-map, and the fixed-carrier limit.

AuthorityEffect: None.

These functions start from an empty preimage or an uncompelled decision.
They call ``refine.py`` for partition refinement and continuation search.
A finite check carries the status FINITELY CHECKED.
"""
from __future__ import annotations

from dataclasses import dataclass

from aleph_ir.domain.refine import (
    block_index,
    distinguishing_word,
    initial_partition_from_readouts,
    refine_partition,
    refines,
)

FINITELY_CHECKED = "FINITELY CHECKED"
OUTCOMES = ("empty", "singleton", "multiple", "equivalent", "unknown")
GOVERNING_SENTENCE = "Lift when compelled. Forget when permitted."


def _status(status: str) -> str:
    if status != FINITELY_CHECKED:
        raise ValueError(f"a finite check uses one status word, got {status!r}")
    return status


def _elements(items) -> list:
    seen = set()
    out = []
    for item in items:
        if item in seen:
            raise ValueError(f"duplicate element: {item!r}")
        seen.add(item)
        out.append(item)
    return out


def _classes(elements: tuple, equivalence) -> tuple:
    if equivalence is None:
        return tuple((item,) for item in elements)
    count = len(elements)
    related = [[False] * count for _ in range(count)]
    for i, left in enumerate(elements):
        for j, right in enumerate(elements):
            related[i][j] = bool(equivalence(left, right))
        if not related[i][i]:
            raise ValueError("admitted comparison is not reflexive")
    for i in range(count):
        for j in range(count):
            if related[i][j] != related[j][i]:
                raise ValueError("admitted comparison is not symmetric")
            if not related[i][j]:
                continue
            for k in range(count):
                if related[j][k] and not related[i][k]:
                    raise ValueError("admitted comparison is not transitive")
    parent = list(range(count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    for i in range(count):
        for j in range(i + 1, count):
            if related[i][j]:
                parent[find(i)] = find(j)
    groups: dict = {}
    for i, item in enumerate(elements):
        groups.setdefault(find(i), []).append(item)
    ordered = []
    seen = set()
    for i in range(count):
        root = find(i)
        if root not in seen:
            seen.add(root)
            ordered.append(tuple(groups[root]))
    return tuple(ordered)


def _blocks(partition) -> tuple:
    return tuple(tuple(block) for block in partition)


@dataclass(frozen=True)
class FiberClassification:
    outcome: str
    elements: tuple
    selected: object | None
    obstruction: tuple | None
    classes: tuple
    examined: bool
    status: str

    def __post_init__(self) -> None:
        if self.outcome not in OUTCOMES:
            raise ValueError(f"unknown fiber outcome: {self.outcome!r}")
        _status(self.status)
        if self.outcome == "unknown":
            if self.elements or self.selected is not None or self.examined:
                raise ValueError("unknown is not an examined empty fiber")
        if self.outcome != "singleton" and self.selected is not None:
            raise ValueError("only a singleton fiber selects an element")
        if self.outcome == "multiple" and not self.obstruction:
            raise ValueError("a multiple fiber keeps its obstruction")
        if self.outcome != "multiple" and self.obstruction is not None:
            raise ValueError("only a multiple fiber retains an obstruction")


@dataclass(frozen=True)
class ForgetDecision:
    permitted: bool
    word: tuple | None
    status: str

    def __post_init__(self) -> None:
        _status(self.status)
        if self.permitted and self.word is not None:
            raise ValueError("a permitted forget has no separating word")
        if not self.permitted and self.word is None:
            raise ValueError("a refused forget keeps the separating word")


@dataclass(frozen=True)
class LiftWitness:
    left: object
    right: object
    word: tuple
    status: str

    def __post_init__(self) -> None:
        _status(self.status)
        if not self.word:
            raise ValueError("a lift witness is a non-empty continuation")


@dataclass(frozen=True)
class LiftDecision:
    performed: bool
    compelled: bool
    witness: LiftWitness | None
    status: str

    def __post_init__(self) -> None:
        _status(self.status)
        if self.performed != self.compelled:
            raise ValueError("a lift is performed only when it is compelled")
        if self.compelled and self.witness is None:
            raise ValueError("a compelled lift retains its witness")
        if not self.compelled and self.witness is not None:
            raise ValueError("an uncompelled lift has no witness")


@dataclass(frozen=True)
class CarrierDemand:
    discharged: bool
    needs_new_carrier: bool
    split: bool
    partition: tuple
    prior_partition: tuple
    coarser_reading: bool
    status: str

    def __post_init__(self) -> None:
        _status(self.status)
        if self.needs_new_carrier and (self.discharged or self.split):
            raise ValueError("an outside value is not discharged by a split")
        if self.discharged and not self.coarser_reading:
            raise ValueError("a discharged split keeps the old report as coarser")


def classify_fiber(examined: bool, elements, equivalence=None) -> FiberClassification:
    """Classify one preimage. Unknown is the unexamined start."""
    if not examined or elements is None:
        return FiberClassification(
            outcome="unknown",
            elements=(),
            selected=None,
            obstruction=None,
            classes=(),
            examined=False,
            status=FINITELY_CHECKED,
        )
    items = tuple(_elements(elements))
    if not items:
        return FiberClassification(
            outcome="empty",
            elements=(),
            selected=None,
            obstruction=None,
            classes=(),
            examined=True,
            status=FINITELY_CHECKED,
        )
    if len(items) == 1:
        return FiberClassification(
            outcome="singleton",
            elements=items,
            selected=items[0],
            obstruction=None,
            classes=(items,),
            examined=True,
            status=FINITELY_CHECKED,
        )
    classes = _classes(items, equivalence)
    if len(classes) == 1:
        return FiberClassification(
            outcome="equivalent",
            elements=items,
            selected=None,
            obstruction=None,
            classes=classes,
            examined=True,
            status=FINITELY_CHECKED,
        )
    return FiberClassification(
        outcome="multiple",
        elements=items,
        selected=None,
        obstruction=classes,
        classes=classes,
        examined=True,
        status=FINITELY_CHECKED,
    )


def fiber_of_report(domain, forget, report, equivalence=None) -> FiberClassification:
    """Preimage of ``report`` under ``forget``, starting from no elements.

    ``forget is None`` is insufficient evidence: the result is unknown,
    the domain is not scanned, and no element is selected.
    """
    if forget is None:
        return classify_fiber(False, None)
    _elements(domain)
    found = tuple(item for item in domain if forget(item) == report)
    return classify_fiber(True, found, equivalence)


def _closed_tables(carrier, readouts, transitions) -> dict:
    """Total closed tables. A missing image raises; it is not a self-loop."""
    transitions = {} if transitions is None else transitions
    refine_partition(list(carrier), readouts=readouts, transitions=transitions)
    tables = {}
    for name, fn in transitions.items():
        if hasattr(fn, "items"):
            tables[name] = {item: fn[item] for item in carrier}
        elif callable(fn):
            tables[name] = {item: fn(item) for item in carrier}
        else:
            raise ValueError(f"transition {name!r} must be a mapping or callable")
    return tables


def forget_decision(left, right, carrier, readouts, transitions) -> ForgetDecision:
    """Permit a forget only when no admitted continuation separates the pair."""
    carrier = _elements(carrier)
    tables = _closed_tables(carrier, readouts, transitions)
    initial = initial_partition_from_readouts(carrier, readouts)
    found = distinguishing_word(left, right, tables, block_index(initial))
    if found is None:
        return ForgetDecision(permitted=True, word=None, status=FINITELY_CHECKED)
    word, _left_image, _right_image = found
    return ForgetDecision(permitted=False, word=tuple(word), status=FINITELY_CHECKED)


def seek_lift_witness(left, right, carrier, readouts, transitions) -> LiftWitness | None:
    """A witness is a pair the current report identifies and a continuation separates."""
    carrier = _elements(carrier)
    tables = _closed_tables(carrier, readouts, transitions)
    initial = initial_partition_from_readouts(carrier, readouts)
    found = distinguishing_word(left, right, tables, block_index(initial))
    if found is None:
        return None
    word, _left_image, _right_image = found
    if not word:
        return None
    return LiftWitness(left=left, right=right, word=tuple(word), status=FINITELY_CHECKED)


def lift_decision(witness: LiftWitness | None) -> LiftDecision:
    """Perform a lift only when ``witness`` compels it. ``None`` does not."""
    if witness is None:
        return LiftDecision(
            performed=False,
            compelled=False,
            witness=None,
            status=FINITELY_CHECKED,
        )
    if not isinstance(witness, LiftWitness) or not witness.word:
        raise ValueError("a compelled lift needs a retained separating witness")
    return LiftDecision(
        performed=True,
        compelled=True,
        witness=witness,
        status=FINITELY_CHECKED,
    )


def carrier_demand(carrier, readouts, transitions=None, demanded=None) -> CarrierDemand:
    """Discharge a split on this carrier, or refuse a value that is not in it.

    An absent ``demanded`` value returns the readout partition unchanged.
    Refinement is not called, so the missing value is not added to a block.
    """
    carrier = _elements(carrier)
    initial = initial_partition_from_readouts(carrier, readouts or {})
    prior = _blocks(initial)
    if demanded is not None and demanded not in set(carrier):
        return CarrierDemand(
            discharged=False,
            needs_new_carrier=True,
            split=False,
            partition=prior,
            prior_partition=prior,
            coarser_reading=False,
            status=FINITELY_CHECKED,
        )
    result = refine_partition(carrier, readouts=readouts, transitions=transitions)
    new = _blocks(result.partition)
    prior = _blocks(result.initial_partition)
    did_split = result.strict_passes > 0
    coarser = refines(result.partition, result.initial_partition)
    return CarrierDemand(
        discharged=bool(did_split and coarser),
        needs_new_carrier=False,
        split=did_split,
        partition=new,
        prior_partition=prior,
        coarser_reading=bool(coarser and did_split),
        status=FINITELY_CHECKED,
    )
