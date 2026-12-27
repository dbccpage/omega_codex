"""Finite-carrier transport evaluation (domain). Layer: domain. Owns partition meet/refinement, decoders and factors_finite. Exact integers/rationals only. Does NOT do I/O.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import FrozenInstanceError, dataclass, field
from types import MappingProxyType
from fractions import Fraction
from typing import Any, Callable, Iterable, Optional, Sequence, Union

from ..domain.component_boundary import Component, display, parent, stable


from .transport_canonical import MAX_FINITE_CARRIER, MISSING, RefusalError, _CHECKED_MINT, _FrozenSnapshot, _carrier_items, _range_length, _set, _snapshot, _thaw, canonical_equal
from .transport_record import CheckedObstructionRecord, ObstructionRecord, TransportRecord, make_obstruction


def make_checked_obstruction(carrier: Sequence,
                             report: Union[Sequence, Callable[[Any], Any]],
                             demand: Union[Sequence, Callable[[Any], Any]],
                             *, left: Any = MISSING, right: Any = MISSING,
                             demand_class: str = "demand",
                             scope: str = "finite-carrier",
                             transport_content_key: Optional[str] = None
                             ) -> CheckedObstructionRecord:
    """Finite-check an O witness against supplied maps/functions.

    Nonempty carrier, present distinct witnesses in it, report/demand
    (aligned sequence or callable) evaluated at both witnesses only:
    equal reports, unequal demands, canonical typed equality.
    Caller-asserted values play no part; nothing is claimed about
    non-witness elements (callable purity assumed).
    """
    items = _carrier_items(carrier)
    if not items:
        raise RefusalError("empty-carrier",
                           "no obstruction witness from an empty carrier")
    if left is MISSING or right is MISSING:
        raise RefusalError("missing-witness",
                           "checked obstruction needs both witnesses")
    index = {_snapshot(item): i for i, item in enumerate(items)}
    for witness in (left, right):
        if _snapshot(witness) not in index:
            raise RefusalError("witness-not-in-carrier",
                               type(witness).__name__)
    if canonical_equal(left, right):
        raise RefusalError("witnesses-not-distinct",
                           "checked O witness needs a != b")
    i, j = index[_snapshot(left)], index[_snapshot(right)]
    report_left = _evaluate_at(items, report, i, "report")
    report_right = _evaluate_at(items, report, j, "report")
    if not canonical_equal(report_left, report_right):
        raise RefusalError("reports-differ",
                           "evaluated reports differ at the witnesses")
    demand_left = _evaluate_at(items, demand, i, "demand")
    demand_right = _evaluate_at(items, demand, j, "demand")
    if canonical_equal(demand_left, demand_right):
        raise RefusalError("demands-equal",
                           "evaluated demands agree at the witnesses")
    return CheckedObstructionRecord(
        _mint=_CHECKED_MINT, left=items[i], right=items[j],
        report_value=report_left, demand_left=demand_left,
        demand_right=demand_right, carrier=items,
        demand_class=demand_class, scope=scope,
        transport_content_key=transport_content_key)


def route_failed_transport(transport: TransportRecord, *,
                           demand_class: str, scope: str,
                           mode: Optional[str] = None,
                           report_left: Any = MISSING,
                           report_right: Any = MISSING,
                           demand_left: Any = MISSING,
                           demand_right: Any = MISSING,
                           left: Any = MISSING, right: Any = MISSING,
                           carrier: Optional[Sequence] = None,
                           report: Any = None, demand: Any = None
                           ) -> Union[ObstructionRecord,
                                      CheckedObstructionRecord]:
    """Attach an obstruction to a transport, linked by content key.

    ``mode`` selects proposed/checked explicitly; ``mode=None`` infers
    checked iff a checked map is supplied.  Extraneous inputs refuse
    ``ambiguous-route-input``; partial checked inputs never downgrade.
    Proposed: claimed values, optional carrier ghost-witness check,
    status ``claimed``, explains nothing.  Checked: carrier+report+
    demand evaluated at witnesses, status ``checked-finite``.
    Binding fence: checked establishes failure of the supplied maps on
    the supplied carrier only -- no field binds maps to the transport's
    endpoints/adapter/relation, maps are not recorded, and
    demand_class/scope/link are caller-asserted labels, so attachment
    does not establish the transport failed.  Shape completeness
    neither blocks nor licenses routing.
    """
    if not isinstance(transport, TransportRecord):
        raise RefusalError("invalid-transport", "needs a TransportRecord")
    if mode not in (None, "proposed", "checked"):
        raise RefusalError("invalid-route-mode",
                           'mode must be None, "proposed", or "checked"')
    try:
        link = transport.content_key()
    except RefusalError:
        raise RefusalError(
            "transport-not-content-addressable",
            "cannot link an obstruction to an inadmissible record") from None
    claimed = (report_left, report_right, demand_left, demand_right)
    claimed_any = any(value is not MISSING for value in claimed)
    claimed_complete = all(value is not MISSING for value in claimed)
    maps_any = report is not None or demand is not None
    selected = mode if mode is not None else (
        "checked" if maps_any else "proposed")
    if selected == "proposed":
        if maps_any:
            raise RefusalError(
                "ambiguous-route-input",
                "proposed route takes claimed values (carrier optional, "
                "ghost-witness check only), not report/demand maps; "
                "omit the maps or use mode='checked'")
        if not claimed_complete:
            raise RefusalError(
                "missing-claimed-values",
                "proposed route needs claimed report/demand values, or "
                "use the checked route (carrier+report+demand)")
        return make_obstruction(
            report_left=report_left, report_right=report_right,
            demand_left=demand_left, demand_right=demand_right,
            demand_class=demand_class, scope=scope, left=left, right=right,
            carrier=carrier, transport_content_key=link)
    if claimed_any:
        raise RefusalError(
            "ambiguous-route-input",
            "checked route evaluates carrier/report/demand and takes no "
            "claimed values; omit them or use mode='proposed'")
    if carrier is None or report is None or demand is None:
        raise RefusalError(
            "incomplete-checked-obstruction-input",
            "checked route needs carrier, report, and demand together")
    return make_checked_obstruction(
        carrier, report, demand, left=left, right=right,
        demand_class=demand_class, scope=scope,
        transport_content_key=link)






def _check_values_length(items: list, values: Any, what: str) -> None:
    """Alignment length check for sequence/range values, pre-materialization."""
    if isinstance(values, range):
        length = _range_length(values)
    elif isinstance(values, (list, tuple)):
        length = len(values)
    else:
        raise RefusalError(f"invalid-{what}-values",
                           f"{what} must be a list, tuple, range, or callable")
    if length != len(items):
        raise RefusalError("values-length-mismatch",
                           f"{what} has {length} values for "
                           f"{len(items)} carrier elements")


def _evaluate_at(items: list, values: Any, index: int, what: str) -> Any:
    """One report/demand value at one carrier index, snapshotted.

    A callable is invoked only at ``items[index]``; a sequence/range is
    length-checked (without materializing a range) and only the indexed
    value is snapshotted, so an inadmissible value elsewhere in the
    sequence does not refuse this evaluation.
    """
    if callable(values):
        try:
            result = values(_thaw(_snapshot(items[index])))
        except RefusalError:
            raise
        except Exception as exc:
            raise RefusalError(
                f"{what}-evaluation-failed",
                f"{type(exc).__name__}: {exc}") from exc
        return _thaw(_snapshot(result))
    _check_values_length(items, values, what)
    return _thaw(_snapshot(values[index]))


def _values_over(items: list, values: Any, what: str) -> list:
    if callable(values):
        return [_evaluate_at(items, values, index, what)
                for index in range(len(items))]
    _check_values_length(items, values, what)
    return [_thaw(_snapshot(value)) for value in values]


def _canonical_partition(blocks: Iterable[Iterable[Any]]) -> tuple[tuple, ...]:
    # Snapshot keys computed once per element; ordering by frozen
    # canonical form is the declared canonical partition order.
    keyed = []
    for block in blocks:
        elements = sorted((_snapshot(item), item) for item in block)
        if elements:
            keyed.append((tuple(k for k, _ in elements),
                          tuple(item for _, item in elements)))
    keyed.sort(key=lambda pair: pair[0])
    return tuple(block for _, block in keyed)


def _partition_by_key(items: list, keys: list) -> tuple[tuple, ...]:
    blocks: dict[Any, list] = {}
    for item, key in zip(items, keys):
        blocks.setdefault(key, []).append(item)
    return _canonical_partition(blocks.values())


def kernel_pattern(carrier: Sequence,
                   report: Union[Sequence, Callable[[Any], Any]]
                   ) -> tuple[tuple, ...]:
    """Canonical partition of ``carrier`` by report value.

    Blocks/elements are canonically ordered (see module note), so equal
    partitions are equal tuples.  The empty carrier's pattern is ``()``.
    """
    items = _carrier_items(carrier)
    values = _values_over(items, report, "report")
    return _partition_by_key(items, [_snapshot(v) for v in values])


def joint_pattern(carrier: Sequence,
                  report: Union[Sequence, Callable[[Any], Any]],
                  demand: Union[Sequence, Callable[[Any], Any]]
                  ) -> tuple[tuple, ...]:
    """Kernel pattern of the Joint report ``x |-> (report x, demand x)``:
    the coarsest partition refining both kernels (their meet), repairing
    exactly the distinctions the demand needs and no others."""
    items = _carrier_items(carrier)
    reports = _values_over(items, report, "report")
    demands = _values_over(items, demand, "demand")
    # Pair of snapshots, not a wrapped tuple value: depth-100 report
    # values joint_pattern admits exactly what kernel_pattern admits.
    keys = [(_snapshot(r), _snapshot(d))
            for r, d in zip(reports, demands)]
    return _partition_by_key(items, keys)


def _validated_partition(partition: Any, what: str) -> list[list]:
    if not isinstance(partition, (list, tuple)):
        raise RefusalError("invalid-partition",
                           f"{what} must be a list/tuple of blocks")
    # Bound the total before snapshotting any element: lengths only, so
    # an over-bound partition refuses carrier-too-large without copying
    # or canonicalizing its elements (bound precedes element validity).
    total = 0
    for block in partition:
        if not isinstance(block, (list, tuple)) or not block:
            raise RefusalError(
                "invalid-partition",
                f"{what} blocks must be nonempty lists/tuples")
        total += len(block)
        if total > MAX_FINITE_CARRIER:
            raise RefusalError("carrier-too-large",
                               f"carrier bound is {MAX_FINITE_CARRIER}")
    blocks = []
    seen: set[str] = set()
    for block in partition:
        elements = [_thaw(_snapshot(item)) for item in block]
        for element in elements:
            key = _snapshot(element)
            if key in seen:
                raise RefusalError("invalid-partition",
                                   f"{what} repeats an element")
            seen.add(key)
        blocks.append(elements)
    return blocks


def _block_index(blocks: list[list]) -> dict:
    return {_snapshot(item): idx
            for idx, block in enumerate(blocks) for item in block}


def meet_partitions(left: Sequence[Sequence], right: Sequence[Sequence]
                    ) -> tuple[tuple, ...]:
    """Meet of two partitions of the same carrier, canonically ordered.

    Element-to-block indexing (linear), not pairwise intersection.
    Malformed partitions (non-sequence blocks, empty/repeated elements,
    different carriers) refuse with ``invalid-partition``.
    """
    left_blocks = _validated_partition(left, "left")
    right_blocks = _validated_partition(right, "right")
    right_index = _block_index(right_blocks)
    if {_snapshot(i) for b in left_blocks for i in b} != set(right_index):
        raise RefusalError("invalid-partition",
                           "partitions cover different carriers")
    cells: dict[tuple[int, int], list] = {}
    for left_idx, block in enumerate(left_blocks):
        for item in block:
            cells.setdefault((left_idx, right_index[_snapshot(item)]),
                             []).append(item)
    return _canonical_partition(cells.values())


def partition_refines(fine: Sequence[Sequence],
                      coarse: Sequence[Sequence]) -> bool:
    """True iff every ``fine`` block is contained in a ``coarse`` block
    (same carrier required, else ``invalid-partition``)."""
    fine_blocks = _validated_partition(fine, "fine")
    coarse_blocks = _validated_partition(coarse, "coarse")
    coarse_index = _block_index(coarse_blocks)
    if {_snapshot(i) for b in fine_blocks for i in b} != set(coarse_index):
        raise RefusalError("invalid-partition",
                           "partitions cover different carriers")
    return all(
        len({coarse_index[_snapshot(item)] for item in block}) == 1
        for block in fine_blocks)


class Decoder(_FrozenSnapshot, Mapping):
    """Immutable finite decoder keyed by canonical typed equality.

    Lookup by original report value (incl. unhashable, ``True`` vs
    ``1``, ``Fraction(1,1)`` vs ``1``); defined only on observed
    reports (finite partial decoder).  Values are fresh copies.
    """

    __slots__ = ("_entries",)  # frozen report -> frozen demand

    def __init__(self, entries: Iterable[tuple[Any, Any]] = ()):
        store: dict[tuple, tuple] = {}
        for report_value, demand_value in entries:
            key = _snapshot(report_value)
            frozen_demand = _snapshot(demand_value)
            if key in store and store[key] != frozen_demand:
                raise RefusalError(
                    "decoder-conflict",
                    "one report value, two demand values")
            store[key] = frozen_demand
        _set(self, _entries=MappingProxyType(store))

    def __getstate__(self) -> dict:
        return {"_entries": dict(self._entries)}

    def __setstate__(self, state: dict) -> None:
        _set(self, _entries=MappingProxyType(state["_entries"]))

    def decode(self, report_value: Any) -> Any:
        key = _snapshot(report_value)
        try:
            return _thaw(self._entries[key])
        except KeyError:
            raise RefusalError("decoder-undefined",
                               f"no demand recorded for report "
                               f"{report_value!r}") from None

    def __getitem__(self, report_value: Any) -> Any:
        return self.decode(report_value)

    def get(self, report_value: Any, default: Any = None) -> Any:
        """Mapping ``get``: an absent (but admissible) report value
        returns ``default`` instead of raising.  An *inadmissible* key
        (float, cyclic, huge int, ...) still refuses with its stable
        code -- malformed is not merely missing, and floats are refused
        everywhere in this module."""
        try:
            return self.decode(report_value)
        except RefusalError as exc:
            if exc.code == "decoder-undefined":
                return default
            raise

    def __contains__(self, report_value: Any) -> bool:
        try:
            return _snapshot(report_value) in self._entries
        except RefusalError:
            return False

    def __iter__(self):
        return iter([_thaw(report) for report in self._entries])

    def __len__(self) -> int:
        return len(self._entries)

    def __eq__(self, other: Any) -> bool:
        if isinstance(other, Decoder):
            return self._entries == other._entries
        if isinstance(other, Mapping):
            try:
                return self._entries == Decoder(other.items())._entries
            except RefusalError:
                return False
        return NotImplemented

    __hash__ = None  # type: ignore[assignment]

    def __repr__(self) -> str:
        inner = ", ".join(
            f"{_thaw(report)!r}: {_thaw(demand)!r}"
            for report, demand in self._entries.items())
        return f"Decoder({{{inner}}})"


@dataclass(frozen=True, init=False)
class FactorsResult:
    """Outcome of :func:`factors_finite`: exactly one of ``decoder`` /
    ``obstruction`` (empty carrier: vacuous decoder, ``vacuous=True``).
    Invariants enforced at construction (``invalid-factors-result``):
    exact-bool flags, flag/field consistency, ``obstruction_pair``
    canonically equal to the checked obstruction's distinct witnesses,
    ``vacuous`` exactly for the empty decoder.  The pair is stored as
    canonical snapshots and exposed as fresh copies, so caller mutation
    cannot move the result.  Shape invariants only: a hand-built result
    claims an outcome no carrier was checked for (API discipline)."""

    factors: bool
    decoder: Optional[Decoder] = None
    obstruction: Optional[CheckedObstructionRecord] = None
    vacuous: bool = False
    _pair: Optional[tuple] = field(default=None, repr=False)

    def __init__(self, factors: bool, decoder: Optional[Decoder] = None,
                 obstruction_pair: Optional[tuple] = None,
                 obstruction: Optional[CheckedObstructionRecord] = None,
                 vacuous: bool = False):
        _set(self, factors=factors, decoder=decoder,
             obstruction=obstruction, vacuous=vacuous, _pair=None)
        self._validate(obstruction_pair)

    @property
    def obstruction_pair(self) -> Optional[tuple]:
        return None if self._pair is None else tuple(
            _thaw(item) for item in self._pair)

    def _validate(self, obstruction_pair: Any) -> None:
        def refuse(detail: str) -> None:
            raise RefusalError("invalid-factors-result", detail)

        if not isinstance(self.factors, bool):
            refuse("factors must be an exact bool")
        if not isinstance(self.vacuous, bool):
            refuse("vacuous must be an exact bool")
        if (self.decoder is None) == (self.obstruction is None):
            refuse("exactly one of decoder/obstruction must be present")
        if self.factors:
            if not isinstance(self.decoder, Decoder):
                refuse("factors=True needs a Decoder")
            if obstruction_pair is not None:
                refuse("factors=True takes no obstruction_pair")
            if self.vacuous != (len(self.decoder) == 0):
                refuse("vacuous holds exactly for the empty decoder")
            return
        if self.vacuous:
            refuse("a non-factoring result is not vacuous")
        if not isinstance(self.obstruction, CheckedObstructionRecord):
            refuse("factors=False needs a CheckedObstructionRecord")
        pair = obstruction_pair
        if not isinstance(pair, tuple) or len(pair) != 2:
            refuse("factors=False needs an obstruction_pair of two witnesses")
        if not canonical_equal(pair[0], self.obstruction.left) \
                or not canonical_equal(pair[1], self.obstruction.right):
            refuse("obstruction_pair must be the obstruction's witnesses")
        if canonical_equal(pair[0], pair[1]):
            refuse("obstruction witnesses must be distinct")
        _set(self, _pair=tuple(_snapshot(value) for value in pair))

    def __bool__(self) -> bool:
        return self.factors


def factors_finite(carrier: Sequence,
                   report: Union[Sequence, Callable[[Any], Any]],
                   demand: Union[Sequence, Callable[[Any], Any]],
                   *, demand_class: str = "demand",
                   scope: str = "finite-carrier") -> FactorsResult:
    """Does demand factor through report on this finite carrier?

    Exhaustively checked under canonical typed equality: either a
    :class:`Decoder` with ``decoder[report x] == demand x`` canonically
    for every carrier element (independently revalidated before
    success), or a finite-checked obstruction pair.  The empty carrier
    factors vacuously (``vacuous=True``): no witness exists there, and
    the empty finite decoder is correct on every (zero) element; this
    asserts no total decoder and no evidence beyond the empty carrier.
    """
    items = _carrier_items(carrier)
    reports = _values_over(items, report, "report")
    demands = _values_over(items, demand, "demand")
    if not items:
        return FactorsResult(factors=True, decoder=Decoder(), vacuous=True)

    first_by_report: dict[tuple, int] = {}
    entries: list[tuple[Any, Any]] = []
    for index, (report_value, demand_value) in enumerate(zip(reports, demands)):
        key = _snapshot(report_value)
        if key not in first_by_report:
            first_by_report[key] = index
            entries.append((report_value, demand_value))
            continue
        first = first_by_report[key]
        if not canonical_equal(demands[first], demand_value):
            obstruction = make_checked_obstruction(
                items, reports, demands,
                left=items[first], right=items[index],
                demand_class=demand_class, scope=scope)
            return FactorsResult(
                factors=False, decoder=None,
                obstruction_pair=(items[first], items[index]),
                obstruction=obstruction)
    decoder = Decoder(entries)
    # Independent validation: decode every element from its original
    # report value and compare canonically with its demand.
    for report_value, demand_value in zip(reports, demands):
        if not canonical_equal(decoder.decode(report_value), demand_value):
            raise RefusalError(
                "decoder-validation-failed",
                "constructed decoder does not reproduce demand")
    return FactorsResult(factors=True, decoder=decoder)
