"""Canonical transport values (domain). Layer: domain, pure. Owns canonicalization, snapshots and the RefusalError/MISSING vocabulary shared by all transport modules. Terminology fence: a shape-complete TransportRecord is never 'verified'; replay/cost fields are caller-asserted; CheckedObstructionRecord is finite-checked over a supplied carrier only, not Lean-proved. Does NOT do I/O or run checkers.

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

__all__ = [
    "Component", "RefusalError", "MISSING", "canonicalize",
    "canonical_json", "canonical_equal", "MAX_CANONICAL_DEPTH",
    "MAX_CANONICAL_INT_BITS", "DeclIdentity", "display_collision",
    "find_display_collisions", "identity_from_display", "LawFingerprint",
    "StructuralLawSignature", "law_candidate_match", "TransportRecord",
    "RELATIONS", "DIRECTIONS", "FULL_ENVIRONMENT_KIND",
    "ObstructionRecord", "CheckedObstructionRecord", "make_obstruction",
    "make_checked_obstruction", "route_failed_transport",
    "MAX_FINITE_CARRIER", "kernel_pattern", "joint_pattern",
    "meet_partitions", "partition_refines", "Decoder", "FactorsResult",
    "factors_finite", "CostVector", "CostAccount", "declared_cost_vector",
    "cost_account", "declared_collection_ratio", "declared_ratio_exact",
]


FULL_ENVIRONMENT_KIND = "full-environment-manifest"


RELATIONS = frozenset({
    "transport",
    "equivalence",
    "definitional-equality",
    "logical-equivalence",
    "refinement",
})


DIRECTIONS = frozenset({"forward", "backward", "bidirectional"})


MAX_FINITE_CARRIER = 10000


MAX_CANONICAL_DEPTH = 100


MAX_CANONICAL_INT_BITS = 2048


_MAX_CANONICAL_NODES = 100000


_HEX64 = re.compile(r"^[0-9a-f]{64}$")


class RefusalError(ValueError):
    """A fail-closed refusal with a stable machine-readable ``code``."""

    def __init__(self, code: str, detail: str = ""):
        self.code = code
        super().__init__(f"{code}: {detail}" if detail else code)


class _MissingType:
    """Explicit missing sentinel, distinct from ``None`` (which may be a
    legitimate carrier/report/demand value)."""

    __slots__ = ()

    _instance = None

    def __new__(cls):
        if cls._instance is None:
            cls._instance = super().__new__(cls)
        return cls._instance

    def __repr__(self) -> str:
        return "MISSING"

    def __bool__(self) -> bool:
        return False


MISSING = _MissingType()


def _check_str(value: str) -> str:
    try:
        encoded = value.encode("utf-8")
    except UnicodeEncodeError:
        raise RefusalError("invalid-unicode",
                           "string contains lone surrogates") from None
    # Base str, so a str subclass is identified with its value and a
    # snapshot never retains the subclass.
    return encoded.decode("utf-8")


def _check_int_magnitude(value: int) -> int:
    """Base ``int`` within the magnitude bound, else ``value-too-large``."""
    if value.bit_length() > MAX_CANONICAL_INT_BITS:
        raise RefusalError(
            "value-too-large",
            f"integer magnitude bound is {MAX_CANONICAL_INT_BITS} bits")
    return int(value)


def canonicalize(obj: Any) -> Any:
    """Typed canonical form of exact data, or ``RefusalError``.

    Accepts None/bool/str/int/Fraction/list/tuple/str-keyed dict;
    refuses floats, sets/bytes, non-string keys, lone surrogates,
    cycles, depth/node/int-magnitude beyond admission bounds, and
    duplicate canonical dict keys.  Subclasses identify with base
    values; shared acyclic substructure is admitted.
    """
    nodes = [0]

    def walk(value: Any, depth: int, active: frozenset) -> Any:
        nodes[0] += 1
        if nodes[0] > _MAX_CANONICAL_NODES:
            raise RefusalError("value-too-large",
                               f"node bound is {_MAX_CANONICAL_NODES}")
        if depth > MAX_CANONICAL_DEPTH:
            raise RefusalError("excessive-nesting",
                               f"depth bound is {MAX_CANONICAL_DEPTH}")
        if value is None:
            return ["none", None]
        if isinstance(value, bool):
            return ["bool", value]
        if isinstance(value, float):
            raise RefusalError("float-refused", repr(value))
        if isinstance(value, int):
            return ["int", _check_int_magnitude(value)]
        if isinstance(value, str):
            return ["str", _check_str(value)]
        if isinstance(value, Fraction):
            return ["fraction", _check_int_magnitude(value.numerator),
                    _check_int_magnitude(value.denominator)]
        if isinstance(value, (list, tuple)):
            marker = id(value)
            if marker in active:
                raise RefusalError("cyclic-value", type(value).__name__)
            tag = "list" if isinstance(value, list) else "tuple"
            inner = active | {marker}
            return [tag, [walk(item, depth + 1, inner) for item in value]]
        if isinstance(value, dict):
            marker = id(value)
            if marker in active:
                raise RefusalError("cyclic-value", "dict")
            inner = active | {marker}
            checked = []
            for key, item in value.items():
                if not isinstance(key, str):
                    # Type name only: repr of a huge int key would itself
                    # raise a bare ValueError at the digit limit.
                    raise RefusalError("non-string-key",
                                       type(key).__name__)
                checked.append((_check_str(key), item))
            # Sorted-key walk: refusal precedence is a function of dict
            # content, not insertion order.  A hash-overriding str
            # subclass can smuggle two keys canonicalizing alike; that
            # snapshot would not be faithful, so refuse it.
            checked.sort(key=lambda pair: pair[0])
            if len({key for key, _ in checked}) != len(checked):
                raise RefusalError("duplicate-canonical-key",
                                   "two dict keys canonicalize alike")
            return ["dict", [[key, walk(item, depth + 1, inner)]
                             for key, item in checked]]
        raise RefusalError("uncanonicalizable", type(value).__name__)

    return walk(obj, 0, frozenset())


def canonical_json(obj: Any) -> str:
    """Deterministic JSON of :func:`canonicalize` (the canonical key)."""
    return json.dumps(canonicalize(obj), sort_keys=True,
                      separators=(",", ":"), ensure_ascii=False)


def canonical_equal(left: Any, right: Any) -> bool:
    """The one typed equality used throughout this module."""
    return canonical_json(left) == canonical_json(right)


def _freeze(canon: Any) -> Any:
    """Canonical form with lists turned to tuples: an immutable snapshot."""
    if isinstance(canon, list):
        return tuple(_freeze(item) for item in canon)
    return canon


def _unfreeze(frozen: Any) -> Any:
    if isinstance(frozen, tuple):
        return [_unfreeze(item) for item in frozen]
    return frozen


def _thaw(frozen: Any) -> Any:
    """Fresh mutable copy of the original value from a frozen snapshot."""
    tag = frozen[0]
    if tag == "none":
        return None
    if tag in ("bool", "int", "str"):
        return frozen[1]
    if tag == "fraction":
        return Fraction(frozen[1], frozen[2])
    if tag == "list":
        return [_thaw(item) for item in frozen[1]]
    if tag == "tuple":
        return tuple(_thaw(item) for item in frozen[1])
    if tag == "dict":
        return {key: _thaw(value) for key, value in frozen[1]}
    raise RefusalError("uncanonicalizable", f"bad snapshot tag {tag!r}")


def _snapshot(obj: Any) -> tuple:
    """Frozen canonical snapshot; raises ``RefusalError`` if inadmissible."""
    return _freeze(canonicalize(obj))


@dataclass(frozen=True)
class _InvalidSnapshot:
    """Marker for a recorded-but-inadmissible field value.  Such a field
    has no content address; the marker carries only the refusal code and
    type name, never caller-mutable state."""

    code: str
    type_name: str


def _snapshot_or_invalid(obj: Any) -> Any:
    try:
        return _snapshot(obj)
    except RefusalError as exc:
        return _InvalidSnapshot(exc.code, type(obj).__name__)


def _digest_canonical(prefix: str, canon: Any) -> str:
    """Digest of an already-canonical preimage.  Indexes, never proves.

    Building digests from stored frozen snapshots (rather than
    re-canonicalizing an assembled payload) means separately admissible
    fields stay addressable when assembled: wrapper depth/nodes are not
    re-charged against per-value admission limits.
    """
    preimage = prefix + "\n" + json.dumps(
        canon, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(preimage.encode("utf-8")).hexdigest()


def _canon_dict(fields: dict) -> list:
    """Canonical form of a dict whose values are already canonical."""
    return ["dict", [[key, fields[key]] for key in sorted(fields)]]


def _thaw_field(frozen: Any) -> Any:
    """Fresh copy of a stored snapshot field (invalid markers as-is)."""
    return frozen if isinstance(frozen, _InvalidSnapshot) else _thaw(frozen)


def _prop(attr: str, thaw: Any = None) -> property:
    """Read-only fresh-copy property over a stored snapshot field."""
    if thaw is None:
        return property(lambda self: getattr(self, attr))
    return property(lambda self: thaw(getattr(self, attr)))


class _FrozenSnapshot:
    """Ordinary immutability for slots snapshot classes.

    Attribute assignment/deletion raise ``FrozenInstanceError`` (as on
    frozen dataclasses); construction uses ``object.__setattr__``.
    ``__getstate__``/``__setstate__`` keep pickle/deepcopy working.
    Not an authority boundary against same-process Python.
    """

    __slots__ = ()

    def __setattr__(self, name: str, value: Any) -> None:
        raise FrozenInstanceError(f"cannot assign to field {name!r}")

    def __delattr__(self, name: str) -> None:
        raise FrozenInstanceError(f"cannot delete field {name!r}")

    def __getstate__(self) -> dict:
        return {slot: getattr(self, slot)
                for slot in type(self).__slots__ if hasattr(self, slot)}

    def __setstate__(self, state: dict) -> None:
        for slot, value in state.items():
            object.__setattr__(self, slot, value)


def _set(obj: Any, **fields: Any) -> None:
    for name, value in fields.items():
        object.__setattr__(obj, name, value)


def _check_nonempty_str(value: Any, code: str, what: str) -> str:
    if not isinstance(value, str) or not value:
        raise RefusalError(code, f"{what} must be a nonempty str")
    return _check_str(value)


def _is_exact_nonneg_int(value: Any) -> bool:
    return (isinstance(value, int) and not isinstance(value, bool)
            and value >= 0
            and value.bit_length() <= MAX_CANONICAL_INT_BITS)


def _int_too_large(value: Any) -> bool:
    return (isinstance(value, int) and not isinstance(value, bool)
            and value.bit_length() > MAX_CANONICAL_INT_BITS)


def _check_denominator(value: Any) -> int:
    """Exact positive denominator within the magnitude bound."""
    if _int_too_large(value):
        raise RefusalError(
            "value-too-large",
            f"denominator magnitude bound is {MAX_CANONICAL_INT_BITS} bits")
    if not _is_exact_nonneg_int(value) or value == 0:
        raise RefusalError("invalid-denominator",
                           "denominator must be an exact positive int")
    return int(value)


def _check_components(value: Any, what: str) -> tuple[Component, ...]:
    if not isinstance(value, tuple):
        raise RefusalError("invalid-components",
                           f"{what} must be a tuple of Component")
    for component in value:
        if not isinstance(component, Component):
            raise RefusalError(
                "invalid-components",
                f"{what} holds a non-Component: {type(component).__name__}")
        if not isinstance(component.text, str) or component.text == "":
            raise RefusalError("invalid-components",
                               f"{what} component text must be a nonempty str")
        _check_str(component.text)
        if not isinstance(component.quoted, bool):
            raise RefusalError("invalid-components",
                               f"{what} component quoted must be a bool")
    return value


_CHECKED_MINT = object()


def _range_length(value: range) -> int:
    """Length of a range by arithmetic, never materializing it.

    ``len(range(...))`` raises ``OverflowError`` past ``sys.maxsize``
    and ``list(range(...))`` materializes; both are refused-by-bound
    here instead.  Endpoints may be huge ints; the arithmetic is exact
    and no decimal conversion is involved.
    """
    start, stop, step = value.start, value.stop, value.step
    if step > 0:
        return max(0, (stop - start + step - 1) // step)
    return max(0, (start - stop - step - 1) // (-step))


def _carrier_items(carrier: Any) -> list:
    # Bound before materialization: a huge range/list/tuple refuses by
    # length, without copying or snapshotting its elements.
    if isinstance(carrier, range):
        if _range_length(carrier) > MAX_FINITE_CARRIER:
            raise RefusalError("carrier-too-large",
                               f"carrier bound is {MAX_FINITE_CARRIER}")
        items = list(carrier)
    elif isinstance(carrier, (list, tuple)):
        if len(carrier) > MAX_FINITE_CARRIER:
            raise RefusalError("carrier-too-large",
                               f"carrier bound is {MAX_FINITE_CARRIER}")
        items = list(carrier)
    else:
        raise RefusalError("invalid-carrier",
                           "carrier must be a list, tuple, or range")
    keys = [_snapshot(item) for item in items]
    if len(set(keys)) != len(keys):
        raise RefusalError("duplicate-carrier-element",
                           "carrier elements must be canonically distinct")
    # Snapshot copies: later mutation of caller-held elements cannot
    # move results derived from this carrier.
    return [_thaw(_snapshot(item)) for item in items]
