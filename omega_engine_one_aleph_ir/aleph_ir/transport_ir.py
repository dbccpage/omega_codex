"""Seam-aware transport records for the Aleph IR.

AuthorityEffect: None.  This module records and checks the *shape* of
transport evidence; it grants no authority, runs no Lean, and proves no
equivalence.  Terminology (coordinated with PR #1500's caller-asserted vs
checker-validated distinction):

* A :class:`TransportRecord` with no refusals is **shape-complete**
  (``record_complete``), never "verified".  Its replay / axiom /
  environment / toolchain / cost fields are **caller-asserted claims**;
  structural validation establishes only that the claims are present and
  well-formed.  There is no checker-evidence type in this module, so
  checked replay is **unresolved** here and promotion to a checked edge
  is refused (:meth:`TransportRecord.promote_to_checked`); a future
  ``verify.py`` evidence type must discharge it.  Shape completeness
  confers no authority on any future checked edge.
* An :class:`ObstructionRecord` is a **claimed** (proposed) obstruction:
  caller-asserted report/demand values, possibly with missing witnesses.
  A :class:`CheckedObstructionRecord` is **finite-checked**: witnesses
  ``a != b`` in a supplied carrier with report/demand *evaluated* at
  ``a`` and ``b`` (``One.Kernel.O`` / ``Cert``).
* Costs are **declared**, not measured; a declared ratio is not verified
  compression, and zero declared costs do not establish a cost-free
  transport.

Provenance of ideas (semantics reimplemented here, no Lean code copied):

* ANA-666 ``ComponentBoundary``: flattening/display forgets quoting and
  boundaries, so ``A.B.C`` and ``A.«B.C»`` collide in display while
  parent, arity, and last component separate them.  Hence
  :class:`DeclIdentity` keys on components + quoting + module/name split
  + ``exact_key`` and treats display as a report only.  ``Component`` /
  ``display`` / ``parent`` / ``stable`` are reused from
  ``aleph_ir.component_boundary``, not duplicated.
* ``One.Kernel``: ``O pi need a b`` is ``pi a = pi b`` and ``need a != need b``;
  ``Factors`` is decodability of demand from report; ``Joint`` is the
  least distinguishing repair; a report's decodability content is its
  kernel pattern.  Hence checked obstructions, :func:`kernel_pattern`,
  :func:`joint_pattern`, :func:`factors_finite`.
* ``One.Fence`` / empty source: an empty carrier has no O witness.  It
  does *not* follow that factorization fails there: the finite partial
  decoder is vacuously correct on an empty carrier (Lean's
  ``empty_source_no_O_and_no_factors`` is the specific ``Unit -> Empty``
  total-decoder case, and ``factors_iff_fiberConstant`` needs
  ``[Nonempty Q]`` for a total decoder).  :func:`factors_finite` therefore
  returns a vacuous finite decoder, labelled ``vacuous=True``; refusing
  it would be evidence policy, not mathematics.
* ``One.Transport`` / ``One.TOEV0``: residuals are explicit data;
  ``residuals=None`` (undeclared) is refused while ``residuals=()``
  (declared: none) is not, and :func:`route_failed_transport` attaches a
  proposed or finite-checked obstruction to a transport record.
* ``One.Erasure.Boundary.noScalar``: no scalar faithfully encodes a
  multi-coordinate cost order.  Costs stay a vector; the only scalar is
  an explicitly declared exact ratio against a supplied denominator,
  which carries strictly different (less) information than the vector.
* ``One.Capacity``: cost is relative to a declared presentation.
  Identical endpoints do not imply an identity endomorphism (a claimed
  automorphism on identical endpoints is representable as-is; no distinct
  exact key may be fabricated for it), and distinct identities do not
  imply an identity-shaped adapter is impossible (a claimed rename /
  definitional unfolding is representable).  The shape checker records
  these claims; it cannot validate them.

Canonical equality: one typed encoding (:func:`canonicalize`, format v2)
is used throughout kernel / factorization / obstruction / decoder.
Every admitted type is tagged, so ``True`` vs ``1``, ``Fraction(1,1)``
vs ``1``, ``Fraction(3,4)`` vs ``["fraction",3,4]``, ``1`` vs ``"1"``,
and tuple vs list are all distinct.  The identifications are exactly:
dict key order, ``Fraction`` normalization (the value itself), and
**subclass-to-base value identification** -- an ``IntEnum`` member is
its ``int`` value, a ``str`` subclass (incl. ``StrEnum``) is its string
value, ``list``/``tuple`` (incl. ``namedtuple``)/``dict``/``Fraction``
subclasses are their base-type values, and snapshots thaw as the base
types.  Subclass identity is not recorded; a caller who needs it must
encode it explicitly (e.g. ``["my-enum", value]``).  Content-address
preimage versions were bumped (``*/v2``) because the encoding changed;
v1 keys are not comparable.  Hashes index, they never prove equivalence.

Integer magnitude is bounded: an ``int`` (or a ``Fraction``
numerator/denominator, a cost, a denominator) beyond
:data:`MAX_CANONICAL_INT_BITS` bits refuses with ``value-too-large``
rather than reaching Python's decimal-conversion limit as a bare
``ValueError`` from JSON/repr.  The bound is fixed (not read from the
interpreter's configurable digit limit) so content addressability is
environment-independent, and it sits below the smallest configurable
digit limit, so admitted values always serialize.  In a
:class:`TransportRecord` such a field is recorded inadmissible: the
refusal taxonomy names the field (e.g. ``invalid-cost:adapter_cost``,
``invalid-adapter``), the record is never shape-complete, and
:meth:`TransportRecord.content_key` refuses
``not-content-addressable``.  Inadmissible records have no content
address and compare equal only to themselves (identity); two distinct
inadmissible records are never equal merely for sharing a refusal.

Records hold immutable canonical snapshots: mutating caller-held inputs
after construction, or mutating any payload a record returns, cannot
change the record, its content key, or its predicates.  Exact integers /
``Fraction`` only -- floats are refused everywhere.  Fail closed:
malformed inputs produce stable refusal codes, not uncontrolled
exceptions.

Pin for the estate this was written against:
``93bb1b931103e483e50c385f448a72ea869d601d``.
"""
from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Iterable, Optional, Sequence, Union

try:  # package import (normal); plain import if run as a loose script
    from .component_boundary import Component, display, parent, stable
except ImportError:  # pragma: no cover - exercised by loose-script runs
    from component_boundary import Component, display, parent, stable  # type: ignore

__all__ = [
    "Component",
    "RefusalError",
    "MISSING",
    "canonicalize",
    "canonical_json",
    "canonical_equal",
    "MAX_CANONICAL_DEPTH",
    "MAX_CANONICAL_INT_BITS",
    "DeclIdentity",
    "display_collision",
    "find_display_collisions",
    "identity_from_display",
    "LawFingerprint",
    "StructuralLawSignature",
    "law_candidate_match",
    "TransportRecord",
    "RELATIONS",
    "DIRECTIONS",
    "FULL_ENVIRONMENT_KIND",
    "ObstructionRecord",
    "CheckedObstructionRecord",
    "make_obstruction",
    "make_checked_obstruction",
    "route_failed_transport",
    "MAX_FINITE_CARRIER",
    "kernel_pattern",
    "joint_pattern",
    "meet_partitions",
    "partition_refines",
    "Decoder",
    "FactorsResult",
    "factors_finite",
    "CostVector",
    "CostAccount",
    "cost_vector",
    "declared_cost_vector",
    "cost_account",
    "collection_ratio",
    "declared_collection_ratio",
    "ratio_exact",
    "declared_ratio_exact",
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
# 2048 bits is at most 617 decimal digits, below Python's smallest
# configurable int<->str digit limit (640), so every admitted integer
# serializes (JSON/repr) in every environment instead of raising a bare
# ValueError at the default 4300-digit limit.  Fixed, not environment-
# derived: whether a value is content-addressable must not depend on
# interpreter flags.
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


# ---------------------------------------------------------------------------
# Canonicalization v2: unambiguous typed encoding of exact data.
#   None -> ["none", null]        bool -> ["bool", b]
#   int  -> ["int", n]            str  -> ["str", s]
#   Fraction -> ["fraction", num, den]
#   list -> ["list", [items]]     tuple -> ["tuple", [items]]
#   dict -> ["dict", [[key, value], ...]] sorted by key
# No two admitted values of different types share an encoding; tuple and
# list are distinct (no declared equivalence).  Identifications: dict key
# order, Fraction normalization, and subclass-to-base values (IntEnum is
# its int, str/list/tuple/dict/Fraction subclasses are their base values;
# subclass identity is not recorded).  Integers beyond
# MAX_CANONICAL_INT_BITS refuse value-too-large.
# ---------------------------------------------------------------------------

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
    """Typed canonical JSON-able form of exact data, or ``RefusalError``.

    Accepts ``None``, ``bool``, ``str`` (valid unicode), ``int``,
    ``Fraction``, lists, tuples, and dicts with string keys.  Refuses
    floats (``float-refused``), sets/bytes/other types
    (``uncanonicalizable``), non-string dict keys, lone surrogates
    (``invalid-unicode``), cyclic structures (``cyclic-value``),
    nesting beyond :data:`MAX_CANONICAL_DEPTH` (``excessive-nesting``),
    and integers (incl. ``Fraction`` numerator/denominator) beyond
    :data:`MAX_CANONICAL_INT_BITS` bits (``value-too-large``) -- never
    a bare ``ValueError`` from decimal conversion.  Subclasses are
    identified with their base-type values (see module docstring).
    Shared (acyclic) substructure is admitted.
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
            pairs = []
            for key, item in value.items():
                if not isinstance(key, str):
                    # Type name only: repr of a huge int key would itself
                    # raise a bare ValueError at the digit limit.
                    raise RefusalError("non-string-key",
                                       type(key).__name__)
                pairs.append([_check_str(key), walk(item, depth + 1, inner)])
            pairs.sort(key=lambda pair: pair[0])
            return ["dict", pairs]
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


def _frozen_key(frozen: Any) -> str:
    return json.dumps(_unfreeze(frozen), sort_keys=True,
                      separators=(",", ":"), ensure_ascii=False)


def _sha256_versioned(prefix: str, payload: Any) -> str:
    """Hash of a versioned canonical preimage.  Indexes, never proves."""
    preimage = prefix + "\n" + canonical_json(payload)
    return hashlib.sha256(preimage.encode("utf-8")).hexdigest()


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


# ---------------------------------------------------------------------------
# 1. Seam-aware declaration identity.
# ---------------------------------------------------------------------------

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


@dataclass(frozen=True)
class DeclIdentity:
    """Identity of a declaration: module + name components, plus exact key.

    ``exact_key=None`` means unrecorded, a distinct identity state from
    any recorded key, never a wildcard.  Display is a report only.
    """

    module: tuple[Component, ...]
    name: tuple[Component, ...]
    exact_key: Optional[str] = None

    def __post_init__(self) -> None:
        _check_components(self.module, "module")
        _check_components(self.name, "name")
        if not self.name:
            raise RefusalError("invalid-components", "name must be nonempty")
        if self.exact_key is not None:
            if not isinstance(self.exact_key, str) or self.exact_key == "":
                raise RefusalError("invalid-exact-key",
                                   "exact_key must be None or a nonempty str")
            _check_str(self.exact_key)

    @property
    def components(self) -> tuple[Component, ...]:
        return self.module + self.name

    def flatten(self) -> str:
        """Dot-joined display of all components.  Report only."""
        return display(self.components)

    def display_text(self) -> str:
        return self.flatten()

    def module_display(self) -> str:
        return display(self.module)

    def name_display(self) -> str:
        return display(self.name)

    def identity_key(self) -> tuple:
        """Structured identity: module/name split, quoting, exact key.

        Equal display with different boundaries, quoting, split, or exact
        key gives different keys.
        """
        return (
            tuple((c.text, c.quoted) for c in self.module),
            tuple((c.text, c.quoted) for c in self.name),
            self.exact_key,
        )

    def identity_digest(self) -> str:
        return _sha256_versioned("decl-identity/v2", self.identity_key())

    def repair_datum(self) -> tuple:
        """``(parent display, arity, last component)`` repair triple.
        Report data, not identity."""
        components = self.components
        last = components[-1]
        return (display(parent(components)), len(components),
                (last.text, last.quoted))

    def stable_with(self, other: "DeclIdentity") -> bool:
        if not isinstance(other, DeclIdentity):
            raise RefusalError("invalid-identity",
                               "stable_with needs a DeclIdentity")
        return (self.exact_key == other.exact_key
                and stable(self.components, other.components))


def display_collision(left: DeclIdentity, right: DeclIdentity) -> bool:
    """Equal display, unequal identity: the ComponentBoundary collision."""
    for value in (left, right):
        if not isinstance(value, DeclIdentity):
            raise RefusalError("invalid-identity",
                               "display_collision needs DeclIdentity values")
    return (left.flatten() == right.flatten()
            and left.identity_key() != right.identity_key())


def find_display_collisions(
        identities: Iterable[DeclIdentity]) -> tuple[tuple[DeclIdentity, DeclIdentity], ...]:
    if isinstance(identities, (str, bytes)) or identities is None:
        raise RefusalError("invalid-identity", "needs an iterable of identities")
    try:
        items = list(identities)
    except TypeError:
        raise RefusalError("invalid-identity",
                           "needs an iterable of identities") from None
    pairs = []
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            if display_collision(items[i], items[j]):
                pairs.append((items[i], items[j]))
    return tuple(pairs)


def identity_from_display(display_text: str) -> DeclIdentity:
    """Refused, always: a display has forgotten boundaries and quoting."""
    raise RefusalError(
        "display-only-identity-refused",
        "cannot recover component boundaries/quoting from a display "
        f"({type(display_text).__name__})")


# ---------------------------------------------------------------------------
# 2. Law fingerprints (declaration-specific) vs structural law signatures
#    (candidate discovery).  Identity is not similarity: two declarations
#    may share a structural signature (candidate pair) while their
#    fingerprints, which carry the full identity_key, differ.  No
#    discovery engine is implemented here.
# ---------------------------------------------------------------------------

def _check_law_fields(law: Any, relation: Any, direction: Any) -> None:
    if not isinstance(law, str) or not law:
        raise RefusalError("invalid-law", "law must be a nonempty str")
    _check_str(law)
    if relation is not None:
        if not isinstance(relation, str) or not relation:
            raise RefusalError("invalid-relation",
                               "relation must be None or a nonempty str")
        _check_str(relation)
    if not isinstance(direction, str) or not direction:
        raise RefusalError("invalid-direction",
                           "direction must be a nonempty str")
    _check_str(direction)


def _snapshot_restrictions(restrictions: Any) -> tuple:
    if not isinstance(restrictions, tuple):
        raise RefusalError("invalid-restrictions",
                           "restrictions must be a tuple")
    frozen = [_snapshot(item) for item in restrictions]
    frozen.sort(key=_frozen_key)
    return tuple(frozen)


class StructuralLawSignature:
    """Subject-free structural signature of a law instance.

    Equality yields a *candidate* pair for checking (candidate
    discovery); it is not equivalence and says nothing about declaration
    identity.  Immutable snapshot semantics as elsewhere.
    """

    __slots__ = ("_law", "_relation", "_direction", "_restrictions",
                 "_substitution")

    match_status_vocabulary = ("candidate", "no-candidate")

    def __init__(self, *, law: str, relation: Optional[str], direction: str,
                 restrictions: tuple = (),
                 substitution_signature: Any = None):
        _check_law_fields(law, relation, direction)
        self._law = law
        self._relation = relation
        self._direction = direction
        self._restrictions = _snapshot_restrictions(restrictions)
        self._substitution = _snapshot(substitution_signature)

    @property
    def law(self) -> str:
        return self._law

    @property
    def relation(self) -> Optional[str]:
        return self._relation

    @property
    def direction(self) -> str:
        return self._direction

    @property
    def restrictions(self) -> tuple:
        return tuple(_thaw(item) for item in self._restrictions)

    @property
    def substitution_signature(self) -> Any:
        return _thaw(self._substitution)

    def preimage(self) -> dict:
        return {
            "law": self._law,
            "relation": self._relation,
            "direction": self._direction,
            "restrictions": [_thaw(item) for item in self._restrictions],
            "substitution_signature": _thaw(self._substitution),
        }

    def signature(self) -> str:
        return _sha256_versioned("structural-law-sig/v1", self.preimage())

    def match_status(self, other: "StructuralLawSignature") -> str:
        if not isinstance(other, StructuralLawSignature):
            raise RefusalError("invalid-signature",
                               "match_status needs a StructuralLawSignature")
        return ("candidate" if self.signature() == other.signature()
                else "no-candidate")

    def __eq__(self, other: Any) -> bool:
        return (isinstance(other, StructuralLawSignature)
                and self.signature() == other.signature())

    def __hash__(self) -> int:
        return hash(self.signature())

    def __repr__(self) -> str:
        return (f"StructuralLawSignature(law={self._law!r}, "
                f"relation={self._relation!r}, direction={self._direction!r})")


class LawFingerprint:
    """Declaration-specific fingerprint of a law instance.

    Preimage ``law-fp/v2`` over the structural signature fields plus the
    subject's **complete** ``DeclIdentity.identity_key()`` (module/name
    split, quoting, exact key) -- flattening subject components would
    lose the module/name boundary.  Candidate discovery is by structural
    signature (:meth:`structural_signature`); fingerprint equality
    additionally requires the same declaration identity.  Neither is
    equivalence: hashes index, they never prove.
    """

    __slots__ = ("_structural", "_subject")

    match_status_vocabulary = ("candidate", "no-candidate")

    def __init__(self, *, law: str, relation: Optional[str], direction: str,
                 subject: DeclIdentity, restrictions: tuple = (),
                 substitution_signature: Any = None):
        if not isinstance(subject, DeclIdentity):
            raise RefusalError("invalid-subject",
                               "subject must be a DeclIdentity (complete "
                               "identity_key required)")
        self._structural = StructuralLawSignature(
            law=law, relation=relation, direction=direction,
            restrictions=restrictions,
            substitution_signature=substitution_signature)
        self._subject = subject

    @classmethod
    def of_subject(cls, *, law: str, relation: Optional[str], direction: str,
                   subject: DeclIdentity, restrictions: tuple = (),
                   substitution_signature: Any = None) -> "LawFingerprint":
        return cls(law=law, relation=relation, direction=direction,
                   subject=subject, restrictions=restrictions,
                   substitution_signature=substitution_signature)

    @property
    def law(self) -> str:
        return self._structural.law

    @property
    def relation(self) -> Optional[str]:
        return self._structural.relation

    @property
    def direction(self) -> str:
        return self._structural.direction

    @property
    def restrictions(self) -> tuple:
        return self._structural.restrictions

    @property
    def substitution_signature(self) -> Any:
        return self._structural.substitution_signature

    @property
    def subject(self) -> DeclIdentity:
        return self._subject

    @property
    def subject_components(self) -> tuple[Component, ...]:
        return self._subject.components

    @property
    def subject_exact_key(self) -> Optional[str]:
        return self._subject.exact_key

    def structural_signature(self) -> StructuralLawSignature:
        return self._structural

    def preimage(self) -> dict:
        payload = self._structural.preimage()
        payload["subject_identity_key"] = self._subject.identity_key()
        return payload

    def fingerprint(self) -> str:
        return _sha256_versioned("law-fp/v2", self.preimage())

    def same_declaration(self, other: "LawFingerprint") -> bool:
        if not isinstance(other, LawFingerprint):
            raise RefusalError("invalid-fingerprint",
                               "same_declaration needs a LawFingerprint")
        return self._subject.identity_key() == other._subject.identity_key()

    def match_status(self, other: "LawFingerprint") -> str:
        return law_candidate_match(self, other)

    def __eq__(self, other: Any) -> bool:
        return (isinstance(other, LawFingerprint)
                and self.fingerprint() == other.fingerprint())

    def __hash__(self) -> int:
        return hash(self.fingerprint())

    def __repr__(self) -> str:
        return (f"LawFingerprint(law={self.law!r}, "
                f"subject={self._subject.flatten()!r})")


def law_candidate_match(left: LawFingerprint, right: LawFingerprint) -> str:
    """``candidate`` iff structural signatures agree, else ``no-candidate``.

    Candidate means "worth sending to a checker"; declaration identity
    may still differ, and no equivalence is claimed.
    """
    if not isinstance(left, LawFingerprint) \
            or not isinstance(right, LawFingerprint):
        raise RefusalError("invalid-fingerprint",
                           "law_candidate_match needs LawFingerprint values")
    return left.structural_signature().match_status(
        right.structural_signature())


# ---------------------------------------------------------------------------
# 3. Transport records: shape completeness is a refusal taxonomy.
# ---------------------------------------------------------------------------

def _is_identity_adapter(tree: Any) -> bool:
    """Explicit identity markers an adapter tree might claim."""
    if isinstance(tree, str):
        return tree == "identity"
    try:
        canon = canonicalize(tree)
    except RefusalError:
        return False
    return canon in (canonicalize(["identity"]),
                     canonicalize({"tag": "identity"}),
                     canonicalize({"identity": True}))


class TransportRecord:
    """One claimed transport between two declaration identities.

    Construction is permissive so incomplete evidence can be *recorded*;
    :meth:`refusals` decides shape completeness.  ``shape_complete``
    (alias ``record_complete``) means only "no refusals": replay,
    axioms, environment, toolchain, adapter, residuals, and costs are
    caller-asserted claims a checker must still discharge.  There is
    deliberately no ``verified`` attribute and no status ``"verified"``
    from structural validation; checked replay is unresolved in this
    module (no checker-evidence type exists here).

    Endpoint/adapter shape rules: distinct endpoints require an adapter
    tree (``missing-adapter``).  Identical endpoints with
    ``adapter_tree=None`` record a claimed identity transport; identical
    endpoints *with* an adapter record a claimed endomorphism /
    automorphism (identical endpoints do not imply identity, and no
    fabricated distinct exact key is needed).  Distinct endpoints with
    an identity-shaped adapter record a claimed identity-shaped adapter
    (distinct identities do not imply that is impossible).  The shape
    checker records these claims; it validates none of them.

    ``residuals=None`` = undeclared (refused); ``residuals=()`` =
    declared none; the distinction is preserved in :meth:`content_key`.
    All payload fields are immutable canonical snapshots; properties
    return fresh copies.
    """

    __slots__ = ("_src", "_dst", "_relation", "_direction", "_adapter",
                 "_context", "_obligations", "_discharged", "_residuals",
                 "_environment_kind", "_toolchain", "_replay_claimed",
                 "_axioms", "_adapter_cost", "_residual_cost",
                 "_certificate_cost")

    def __init__(self, *, src: Any, dst: Any, relation: Any, direction: Any,
                 adapter_tree: Any = None, context: Any = (),
                 obligations: Any = (), discharged: Any = (),
                 residuals: Any = None, environment_kind: Any = None,
                 toolchain: Any = None, replay_claimed: Any = False,
                 axioms: Any = (), adapter_cost: Any = 0,
                 residual_cost: Any = 0, certificate_cost: Any = 0):
        # DeclIdentity endpoints are already immutable; anything else is
        # snapshotted so later mutation cannot move the record.
        self._src = src if isinstance(src, DeclIdentity) \
            else _snapshot_or_invalid(src)
        self._dst = dst if isinstance(dst, DeclIdentity) \
            else _snapshot_or_invalid(dst)
        self._relation = _snapshot_or_invalid(relation)
        self._direction = _snapshot_or_invalid(direction)
        self._adapter = None if adapter_tree is None \
            else _snapshot_or_invalid(adapter_tree)
        self._context = _snapshot_or_invalid(context)
        self._obligations = _snapshot_or_invalid(obligations)
        self._discharged = _snapshot_or_invalid(discharged)
        self._residuals = None if residuals is None \
            else _snapshot_or_invalid(residuals)
        self._environment_kind = _snapshot_or_invalid(environment_kind)
        self._toolchain = _snapshot_or_invalid(toolchain)
        self._replay_claimed = _snapshot_or_invalid(replay_claimed)
        self._axioms = _snapshot_or_invalid(axioms)
        self._adapter_cost = _snapshot_or_invalid(adapter_cost)
        self._residual_cost = _snapshot_or_invalid(residual_cost)
        self._certificate_cost = _snapshot_or_invalid(certificate_cost)

    # -- field access (fresh copies; mutation cannot move the record) ----
    @property
    def src(self) -> Any:
        return self._src if isinstance(self._src, DeclIdentity) \
            else _thaw(self._src) if not isinstance(self._src, _InvalidSnapshot) \
            else self._src

    @property
    def dst(self) -> Any:
        return self._dst if isinstance(self._dst, DeclIdentity) \
            else _thaw(self._dst) if not isinstance(self._dst, _InvalidSnapshot) \
            else self._dst

    @property
    def relation(self) -> Any:
        return _thaw(self._relation) \
            if not isinstance(self._relation, _InvalidSnapshot) else self._relation

    @property
    def direction(self) -> Any:
        return _thaw(self._direction) \
            if not isinstance(self._direction, _InvalidSnapshot) else self._direction

    @property
    def adapter_tree(self) -> Any:
        if self._adapter is None:
            return None
        return _thaw(self._adapter) \
            if not isinstance(self._adapter, _InvalidSnapshot) else self._adapter

    @property
    def context(self) -> Any:
        return _thaw(self._context) \
            if not isinstance(self._context, _InvalidSnapshot) else self._context

    @property
    def obligations(self) -> Any:
        return _thaw(self._obligations) \
            if not isinstance(self._obligations, _InvalidSnapshot) \
            else self._obligations

    @property
    def discharged(self) -> Any:
        return _thaw(self._discharged) \
            if not isinstance(self._discharged, _InvalidSnapshot) \
            else self._discharged

    @property
    def residuals(self) -> Any:
        if self._residuals is None:
            return None
        return _thaw(self._residuals) \
            if not isinstance(self._residuals, _InvalidSnapshot) \
            else self._residuals

    @property
    def environment_kind(self) -> Any:
        return _thaw(self._environment_kind) \
            if not isinstance(self._environment_kind, _InvalidSnapshot) \
            else self._environment_kind

    @property
    def toolchain(self) -> Any:
        return _thaw(self._toolchain) \
            if not isinstance(self._toolchain, _InvalidSnapshot) \
            else self._toolchain

    @property
    def replay_claimed(self) -> Any:
        """Caller-asserted replay claim.  Not checker-validated."""
        return _thaw(self._replay_claimed) \
            if not isinstance(self._replay_claimed, _InvalidSnapshot) \
            else self._replay_claimed

    @property
    def axioms(self) -> Any:
        return _thaw(self._axioms) \
            if not isinstance(self._axioms, _InvalidSnapshot) else self._axioms

    @property
    def adapter_cost(self) -> Any:
        return _thaw(self._adapter_cost) \
            if not isinstance(self._adapter_cost, _InvalidSnapshot) \
            else self._adapter_cost

    @property
    def residual_cost(self) -> Any:
        return _thaw(self._residual_cost) \
            if not isinstance(self._residual_cost, _InvalidSnapshot) \
            else self._residual_cost

    @property
    def certificate_cost(self) -> Any:
        return _thaw(self._certificate_cost) \
            if not isinstance(self._certificate_cost, _InvalidSnapshot) \
            else self._certificate_cost

    @property
    def adapter_is_identity_claimed(self) -> bool:
        return self._adapter is not None \
            and not isinstance(self._adapter, _InvalidSnapshot) \
            and _is_identity_adapter(_thaw(self._adapter))

    # -- refusal taxonomy -------------------------------------------------
    def refusals(self) -> tuple[str, ...]:
        """Stable refusal codes; never raises for malformed fields."""
        codes: list[str] = []
        src_ok = isinstance(self._src, DeclIdentity)
        dst_ok = isinstance(self._dst, DeclIdentity)
        if not src_ok:
            codes.append("invalid-src")
        if not dst_ok:
            codes.append("invalid-dst")
        relation = self.relation
        if not isinstance(relation, str) or relation not in RELATIONS:
            codes.append("invalid-relation")
        direction = self.direction
        if not isinstance(direction, str) or direction not in DIRECTIONS:
            codes.append("invalid-direction")

        if src_ok and dst_ok:
            identical = self._src.identity_key() == self._dst.identity_key()
            if not identical and self._adapter is None:
                codes.append("missing-adapter")
            # Identical endpoints + adapter (claimed endomorphism) and
            # distinct endpoints + identity-shaped adapter are both
            # representable claims; shape alone refutes neither.
        if isinstance(self._adapter, _InvalidSnapshot):
            codes.append("invalid-adapter")

        context = self.context
        if not isinstance(context, tuple):
            codes.append("invalid-context")
        else:
            seen_names = set()
            for entry in context:
                if not (isinstance(entry, tuple) and len(entry) == 2
                        and isinstance(entry[0], str) and entry[0]):
                    codes.append("invalid-context")
                    break
                if entry[0] in seen_names:
                    codes.append("invalid-context")
                    break
                seen_names.add(entry[0])
                # entry[1] came from a canonical snapshot, hence admissible.

        obligation_keys = discharged_keys = None
        for field_name, value in (("obligations", self.obligations),
                                  ("discharged", self.discharged)):
            if not isinstance(value, tuple):
                codes.append(f"invalid-{field_name}")
                continue
            keys = [canonical_json(item) for item in value]
            if len(set(keys)) != len(keys):
                codes.append(f"duplicate-{field_name}")
            if field_name == "obligations":
                obligation_keys = set(keys)
            else:
                discharged_keys = set(keys)
        if obligation_keys is not None and discharged_keys is not None:
            if obligation_keys - discharged_keys:
                codes.append("undischarged-obligations")
            if discharged_keys - obligation_keys:
                codes.append("discharged-not-obligated")

        if self._residuals is None:
            codes.append("undeclared-residuals")
        elif not isinstance(self.residuals, tuple):
            codes.append("invalid-residuals")

        if self.environment_kind != FULL_ENVIRONMENT_KIND:
            codes.append("environment-not-full-manifest")
        toolchain = self.toolchain
        if not isinstance(toolchain, str) or not toolchain:
            codes.append("missing-toolchain")
        if self.replay_claimed is not True:
            codes.append("replay-not-claimed")

        axioms = self.axioms
        if not isinstance(axioms, tuple) or any(
                not isinstance(a, str) or not a for a in axioms):
            codes.append("invalid-axioms")
        elif any(a == "sorryAx" or a.endswith(".sorryAx") for a in axioms):
            codes.append("sorry-axiom")

        for field_name in ("adapter_cost", "residual_cost", "certificate_cost"):
            if not _is_exact_nonneg_int(getattr(self, field_name)):
                codes.append(f"invalid-cost:{field_name}")

        return tuple(dict.fromkeys(codes))

    def refusal(self) -> Optional[str]:
        codes = self.refusals()
        return codes[0] if codes else None

    @property
    def shape_complete(self) -> bool:
        """No refusals.  Shape only; claims remain caller-asserted."""
        return not self.refusals()

    @property
    def record_complete(self) -> bool:
        return self.shape_complete

    @property
    def replay_status(self) -> str:
        return "caller-asserted" if self.replay_claimed is True \
            else "not-claimed"

    @property
    def checked_status(self) -> str:
        """No checker-evidence type exists in this module."""
        return "unresolved"

    def completeness(self) -> dict:
        codes = self.refusals()
        return {
            "shape_complete": not codes,
            "record_complete": not codes,
            "status": "shape-complete" if not codes else "refused",
            "refusals": list(codes),
            "replay_status": self.replay_status,
            "checked_status": self.checked_status,
            "authority_effect": "None",
        }

    def promote_to_checked(self, checker_evidence: Any = None) -> Any:
        """Refused: promotion needs explicit checker evidence, and no
        checker-evidence type exists in this module.  A caller-supplied
        boolean/object cannot self-authorize a checked edge; shape
        completeness confers no authority."""
        raise RefusalError(
            "checked-replay-unresolved",
            "no checker-evidence type in transport_ir; replay/axiom/"
            "environment claims are caller-asserted until a checker "
            "(verify.py) discharges them")

    def _payload(self) -> dict:
        def endpoint(value: Any) -> Any:
            if isinstance(value, DeclIdentity):
                return value.identity_key()
            if isinstance(value, _InvalidSnapshot):
                raise RefusalError("not-content-addressable",
                                   f"endpoint inadmissible: {value.code}")
            return _thaw(value)

        def field(value: Any, name: str) -> Any:
            if isinstance(value, _InvalidSnapshot):
                raise RefusalError("not-content-addressable",
                                   f"{name} inadmissible: {value.code}")
            return _thaw(value)

        return {
            "src": endpoint(self._src),
            "dst": endpoint(self._dst),
            "relation": field(self._relation, "relation"),
            "direction": field(self._direction, "direction"),
            "adapter_tree": None if self._adapter is None
            else field(self._adapter, "adapter_tree"),
            "context": field(self._context, "context"),
            "obligations": field(self._obligations, "obligations"),
            "discharged": field(self._discharged, "discharged"),
            "residuals": None if self._residuals is None
            else field(self._residuals, "residuals"),
            "environment_kind": field(self._environment_kind,
                                      "environment_kind"),
            "toolchain": field(self._toolchain, "toolchain"),
            "replay_claimed": field(self._replay_claimed, "replay_claimed"),
            "axioms": field(self._axioms, "axioms"),
            "adapter_cost": field(self._adapter_cost, "adapter_cost"),
            "residual_cost": field(self._residual_cost, "residual_cost"),
            "certificate_cost": field(self._certificate_cost,
                                      "certificate_cost"),
        }

    def content_key(self) -> str:
        """Versioned content address (``transport-record/v2``) over every
        field; endpoint identity keys, not displays.  Raises
        ``RefusalError("not-content-addressable")`` if a field was
        inadmissible (e.g. cyclic/float): such a record gets no address.
        The key indexes the record; it proves nothing about its claims.
        """
        return _sha256_versioned("transport-record/v2", self._payload())

    def __eq__(self, other: Any) -> bool:
        """Equality is content-key equality, nothing else.

        An inadmissible record (cyclic/float/huge field, ...) has no
        content address, so it compares equal only to itself (identity):
        two distinct inadmissible records are never equal merely for
        sharing refusals -- a cyclic adapter and a float adapter are
        different records, and even two cyclic adapters are not thereby
        the same record.
        """
        if self is other:
            return True
        if not isinstance(other, TransportRecord):
            return NotImplemented
        try:
            return self.content_key() == other.content_key()
        except RefusalError:
            return False

    __hash__ = None  # type: ignore[assignment]

    def __repr__(self) -> str:
        return (f"TransportRecord(status="
                f"{'shape-complete' if self.shape_complete else 'refused'})")


# ---------------------------------------------------------------------------
# 4. Obstructions: claimed records vs finite-checked witnesses.
# ---------------------------------------------------------------------------

def _check_demand_scope(demand_class: Any, scope: Any,
                        transport_content_key: Any) -> None:
    if not isinstance(demand_class, str) or not demand_class:
        raise RefusalError("invalid-demand-class",
                           "demand_class must be a nonempty str")
    _check_str(demand_class)
    if not isinstance(scope, str) or not scope:
        raise RefusalError("invalid-scope", "scope must be a nonempty str")
    _check_str(scope)
    if transport_content_key is not None and not (
            isinstance(transport_content_key, str)
            and _HEX64.match(transport_content_key)):
        raise RefusalError("invalid-transport-content-key",
                           "must be None or a sha256 hex digest")


def _witness_snapshot(value: Any) -> Any:
    """Snapshot a witness, preserving MISSING vs None distinction."""
    if value is MISSING:
        return ("missing",)
    return _snapshot(value)


def _witness_thaw(frozen: Any) -> Any:
    if frozen == ("missing",):
        return MISSING
    return _thaw(frozen)


class ObstructionRecord:
    """A **claimed** (proposed) obstruction: caller-asserted values.

    Construction checks only that the asserted reports are canonically
    equal and asserted demands canonically unequal, and that present
    witnesses are distinct.  Witnesses may be :data:`MISSING` (explicit
    sentinel; ``None`` remains an admissible value).  Nothing here is
    evaluated against a carrier or maps, so this record explains no
    failure by itself; use :func:`make_checked_obstruction` for a
    finite-checked witness.  Immutable snapshot semantics.
    """

    __slots__ = ("_report_left", "_report_right", "_demand_left",
                 "_demand_right", "_demand_class", "_scope", "_left",
                 "_right", "_transport_content_key")

    status = "claimed"
    checked = False
    evidence_class = "caller-asserted"

    def __init__(self, *, report_left: Any, report_right: Any,
                 demand_left: Any, demand_right: Any, demand_class: str,
                 scope: str, left: Any = MISSING, right: Any = MISSING,
                 transport_content_key: Optional[str] = None):
        _check_demand_scope(demand_class, scope, transport_content_key)
        self._report_left = _snapshot(report_left)
        self._report_right = _snapshot(report_right)
        self._demand_left = _snapshot(demand_left)
        self._demand_right = _snapshot(demand_right)
        self._left = _witness_snapshot(left)
        self._right = _witness_snapshot(right)
        self._demand_class = demand_class
        self._scope = scope
        self._transport_content_key = transport_content_key
        if self._report_left != self._report_right:
            raise RefusalError("reports-differ",
                               "an O witness needs equal reports")
        if self._demand_left == self._demand_right:
            raise RefusalError("demands-equal",
                               "an O witness needs unequal demands")
        if left is not MISSING and right is not MISSING \
                and self._left == self._right:
            raise RefusalError(
                "witnesses-not-distinct",
                "same element on both sides cannot carry two demands "
                "(O is irreflexive)")

    @property
    def report_left(self) -> Any:
        return _thaw(self._report_left)

    @property
    def report_right(self) -> Any:
        return _thaw(self._report_right)

    @property
    def demand_left(self) -> Any:
        return _thaw(self._demand_left)

    @property
    def demand_right(self) -> Any:
        return _thaw(self._demand_right)

    @property
    def demand_class(self) -> str:
        return self._demand_class

    @property
    def scope(self) -> str:
        return self._scope

    @property
    def left(self) -> Any:
        return _witness_thaw(self._left)

    @property
    def right(self) -> Any:
        return _witness_thaw(self._right)

    @property
    def transport_content_key(self) -> Optional[str]:
        return self._transport_content_key

    def _payload(self) -> dict:
        return {
            "status": self.status,
            "report_left": _thaw(self._report_left),
            "report_right": _thaw(self._report_right),
            "demand_left": _thaw(self._demand_left),
            "demand_right": _thaw(self._demand_right),
            "demand_class": self._demand_class,
            "scope": self._scope,
            # Tuple wrappers keep MISSING distinct from every present
            # value, including a present ("missing",) tuple.
            "left": ("missing",) if self._left == ("missing",)
            else ("present", _thaw(self._left)),
            "right": ("missing",) if self._right == ("missing",)
            else ("present", _thaw(self._right)),
            "transport_content_key": self._transport_content_key,
        }

    def content_key(self) -> str:
        return _sha256_versioned("obstruction-record/v2", self._payload())

    def __eq__(self, other: Any) -> bool:
        return type(other) is ObstructionRecord \
            and self.content_key() == other.content_key()

    def __hash__(self) -> int:
        return hash(self.content_key())

    def __repr__(self) -> str:
        return (f"ObstructionRecord(status='claimed', "
                f"demand_class={self._demand_class!r}, scope={self._scope!r})")


class CheckedObstructionRecord:
    """A **finite-checked** O witness (``One.Kernel.Cert`` shape).

    Minted only by :func:`make_checked_obstruction` /
    :func:`factors_finite`, which evaluate report/demand at distinct
    carrier elements ``a != b`` and check ``report(a) == report(b)``
    and ``demand(a) != demand(b)`` under canonical typed equality.
    Checked only over the supplied finite carrier/maps; it establishes
    that no decoder exists for *those* maps on *that* carrier, nothing
    beyond.  Immutable snapshot semantics.
    """

    __slots__ = ("_left", "_right", "_report", "_demand_left",
                 "_demand_right", "_carrier", "_demand_class", "_scope",
                 "_transport_content_key")

    status = "checked-finite"
    checked = True
    evidence_class = "finite-checked"

    def __init__(self, *, _mint: object, left: Any, right: Any,
                 report_value: Any, demand_left: Any, demand_right: Any,
                 carrier: Sequence, demand_class: str, scope: str,
                 transport_content_key: Optional[str] = None):
        if _mint is not _CHECKED_MINT:
            raise RefusalError(
                "checked-obstruction-not-mintable",
                "use make_checked_obstruction so witnesses are evaluated")
        _check_demand_scope(demand_class, scope, transport_content_key)
        self._left = _snapshot(left)
        self._right = _snapshot(right)
        self._report = _snapshot(report_value)
        self._demand_left = _snapshot(demand_left)
        self._demand_right = _snapshot(demand_right)
        self._carrier = tuple(_snapshot(item) for item in carrier)
        self._demand_class = demand_class
        self._scope = scope
        self._transport_content_key = transport_content_key

    @property
    def left(self) -> Any:
        return _thaw(self._left)

    @property
    def right(self) -> Any:
        return _thaw(self._right)

    @property
    def report_value(self) -> Any:
        return _thaw(self._report)

    @property
    def report_left(self) -> Any:
        return self.report_value

    @property
    def report_right(self) -> Any:
        return self.report_value

    @property
    def demand_left(self) -> Any:
        return _thaw(self._demand_left)

    @property
    def demand_right(self) -> Any:
        return _thaw(self._demand_right)

    @property
    def carrier(self) -> tuple:
        return tuple(_thaw(item) for item in self._carrier)

    @property
    def demand_class(self) -> str:
        return self._demand_class

    @property
    def scope(self) -> str:
        return self._scope

    @property
    def transport_content_key(self) -> Optional[str]:
        return self._transport_content_key

    def content_key(self) -> str:
        return _sha256_versioned("checked-obstruction/v1", {
            "status": self.status,
            "left": _thaw(self._left),
            "right": _thaw(self._right),
            "report_value": _thaw(self._report),
            "demand_left": _thaw(self._demand_left),
            "demand_right": _thaw(self._demand_right),
            "carrier": [_thaw(item) for item in self._carrier],
            "demand_class": self._demand_class,
            "scope": self._scope,
            "transport_content_key": self._transport_content_key,
        })

    def __eq__(self, other: Any) -> bool:
        return type(other) is CheckedObstructionRecord \
            and self.content_key() == other.content_key()

    def __hash__(self) -> int:
        return hash(self.content_key())

    def __repr__(self) -> str:
        return (f"CheckedObstructionRecord(status='checked-finite', "
                f"left={self.left!r}, right={self.right!r})")


_CHECKED_MINT = object()


def make_obstruction(*, report_left: Any, report_right: Any,
                     demand_left: Any, demand_right: Any,
                     demand_class: str, scope: str,
                     left: Any = MISSING, right: Any = MISSING,
                     carrier: Optional[Sequence] = None,
                     transport_content_key: Optional[str] = None
                     ) -> ObstructionRecord:
    """Build a **claimed** obstruction record.

    If ``carrier`` is supplied, both witnesses must be present, distinct,
    and in the carrier -- a supplied carrier is never bypassed by missing
    witnesses.  Even then the record stays claimed: report/demand values
    are caller-asserted, not evaluated.  For evaluation use
    :func:`make_checked_obstruction`.
    """
    if carrier is not None:
        items = _carrier_items(carrier)
        if not items:
            raise RefusalError("empty-carrier",
                               "no obstruction witness from an empty carrier")
        if left is MISSING or right is MISSING:
            raise RefusalError("missing-witness",
                               "carrier supplied but witness missing")
        keys = {canonical_json(item) for item in items}
        for witness in (left, right):
            if canonical_json(witness) not in keys:
                raise RefusalError("witness-not-in-carrier",
                                   type(witness).__name__)
    return ObstructionRecord(
        report_left=report_left, report_right=report_right,
        demand_left=demand_left, demand_right=demand_right,
        demand_class=demand_class, scope=scope, left=left, right=right,
        transport_content_key=transport_content_key)


def make_checked_obstruction(carrier: Sequence,
                             report: Union[Sequence, Callable[[Any], Any]],
                             demand: Union[Sequence, Callable[[Any], Any]],
                             *, left: Any = MISSING, right: Any = MISSING,
                             demand_class: str = "demand",
                             scope: str = "finite-carrier",
                             transport_content_key: Optional[str] = None
                             ) -> CheckedObstructionRecord:
    """Finite-check an O witness against supplied maps/functions.

    Requires a nonempty carrier, present distinct witnesses ``a != b``
    in it, and evaluates ``report``/``demand`` (aligned sequence or
    callable) at both: ``report(a) == report(b)`` canonically and
    ``demand(a) != demand(b)`` canonically.  Caller-asserted values
    play no part.

    Only the two witnesses are evaluated: a callable that raises (or a
    sequence holding an inadmissible value) at a non-witness element
    does not refuse a valid witness pair, and no claim is made about
    report/demand anywhere else on the carrier.  Sequence/range values
    must still align in length with the carrier.
    """
    items = _carrier_items(carrier)
    if not items:
        raise RefusalError("empty-carrier",
                           "no obstruction witness from an empty carrier")
    if left is MISSING or right is MISSING:
        raise RefusalError("missing-witness",
                           "checked obstruction needs both witnesses")
    index = {canonical_json(item): i for i, item in enumerate(items)}
    for witness in (left, right):
        if canonical_json(witness) not in index:
            raise RefusalError("witness-not-in-carrier",
                               type(witness).__name__)
    if canonical_equal(left, right):
        raise RefusalError("witnesses-not-distinct",
                           "checked O witness needs a != b")
    i, j = index[canonical_json(left)], index[canonical_json(right)]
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
    """Attach an obstruction to a transport record, linked by content key.

    Two routes, distinguished by the result's ``status``.  ``mode``
    (``"proposed"`` / ``"checked"``) selects one explicitly; with
    ``mode=None`` the route is inferred by one rule: supplying either
    checked map (``report``/``demand``) selects the checked route,
    otherwise the proposed route.  Extraneous inputs for the selected
    route refuse (``ambiguous-route-input``) rather than being ignored,
    and partial checked inputs never downgrade to a proposed record.

    * **Checked** -- ``carrier`` + ``report`` + ``demand`` +
      ``left``/``right``, no claimed values: witnesses are evaluated
      (:func:`make_checked_obstruction`); the result is
      ``checked-finite`` and does explain failure of those maps.
      Missing any of carrier/report/demand refuses
      ``incomplete-checked-obstruction-input``.
    * **Proposed** -- claimed ``report_left``/``report_right`` /
      ``demand_left``/``demand_right``, no checked maps; the result is
      ``claimed`` and explains nothing until checked.  ``carrier`` is
      optional here and, when supplied, is a **ghost-witness check**:
      both witnesses must be present, distinct, and in the carrier
      (:func:`make_obstruction`), so a proposed record cannot name
      witnesses outside its declared carrier -- but the claimed
      report/demand values are still not evaluated, and the record
      stays ``claimed``, never ``checked-finite``.

    Shape completeness neither blocks nor licenses routing: a
    shape-complete record can still fail checking, and a refused record
    is not thereby explained.  What matters is the obstruction's own
    evidence class.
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


# ---------------------------------------------------------------------------
# 5. Finite kernel patterns, Joint (least repair), and Factors.
#    Partitions have one canonical representation: elements within a
#    block sorted by canonical key, blocks sorted by their element keys.
#    Hence kernel(Joint) == meet(kernel, kernel) as tuples, not merely
#    extensionally.  All comparisons use canonical typed equality.
# ---------------------------------------------------------------------------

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
    keys = [canonical_json(item) for item in items]
    if len(set(keys)) != len(keys):
        raise RefusalError("duplicate-carrier-element",
                           "carrier elements must be canonically distinct")
    # Snapshot copies: later mutation of caller-held elements cannot
    # move results derived from this carrier.
    return [_thaw(_snapshot(item)) for item in items]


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
    canonical_blocks = []
    for block in blocks:
        elements = sorted(block, key=canonical_json)
        if elements:
            canonical_blocks.append(tuple(elements))
    canonical_blocks.sort(
        key=lambda block: tuple(canonical_json(item) for item in block))
    return tuple(canonical_blocks)


def _partition_by_key(items: list, keys: list[str]) -> tuple[tuple, ...]:
    blocks: dict[str, list] = {}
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
    return _partition_by_key(items, [canonical_json(v) for v in values])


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
    keys = [canonical_json((r, d)) for r, d in zip(reports, demands)]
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
            key = canonical_json(element)
            if key in seen:
                raise RefusalError("invalid-partition",
                                   f"{what} repeats an element")
            seen.add(key)
        blocks.append(elements)
    return blocks


def meet_partitions(left: Sequence[Sequence], right: Sequence[Sequence]
                    ) -> tuple[tuple, ...]:
    """Meet of two partitions of the same carrier, canonically ordered.

    Element-to-block indexing (linear), not pairwise intersection.
    Malformed partitions (non-sequence blocks, empty/repeated elements,
    different carriers) refuse with ``invalid-partition``.
    """
    left_blocks = _validated_partition(left, "left")
    right_blocks = _validated_partition(right, "right")
    right_index: dict[str, int] = {}
    for idx, block in enumerate(right_blocks):
        for item in block:
            right_index[canonical_json(item)] = idx
    left_keys = {canonical_json(item) for block in left_blocks for item in block}
    if left_keys != set(right_index):
        raise RefusalError("invalid-partition",
                           "partitions cover different carriers")
    cells: dict[tuple[int, int], list] = {}
    for left_idx, block in enumerate(left_blocks):
        for item in block:
            cells.setdefault((left_idx, right_index[canonical_json(item)]),
                             []).append(item)
    return _canonical_partition(cells.values())


def partition_refines(fine: Sequence[Sequence],
                      coarse: Sequence[Sequence]) -> bool:
    """True iff every ``fine`` block is contained in a ``coarse`` block
    (same carrier required, else ``invalid-partition``)."""
    fine_blocks = _validated_partition(fine, "fine")
    coarse_blocks = _validated_partition(coarse, "coarse")
    coarse_index: dict[str, int] = {}
    for idx, block in enumerate(coarse_blocks):
        for item in block:
            coarse_index[canonical_json(item)] = idx
    if {canonical_json(i) for b in fine_blocks for i in b} != set(coarse_index):
        raise RefusalError("invalid-partition",
                           "partitions cover different carriers")
    return all(
        len({coarse_index[canonical_json(item)] for item in block}) == 1
        for block in fine_blocks)


class Decoder(Mapping):
    """Immutable finite decoder keyed by canonical typed equality.

    Lookup accepts the *original* report value -- including unhashable
    values, ``True`` vs ``1``, ``Fraction(1,1)`` vs ``1`` -- and resolves
    it by canonical key, so distinct report values never collide in a
    Python dict.  Defined only on observed report values (a finite
    partial decoder; extending to a total Lean ``Factors`` decoder needs
    a default/codomain inhabitant).  Values returned are fresh copies.
    """

    __slots__ = ("_entries",)  # canonical key -> (frozen report, frozen demand)

    def __init__(self, entries: Iterable[tuple[Any, Any]] = ()):
        store: dict[str, tuple] = {}
        for report_value, demand_value in entries:
            key = canonical_json(report_value)
            frozen_demand = _snapshot(demand_value)
            if key in store and store[key][1] != frozen_demand:
                raise RefusalError(
                    "decoder-conflict",
                    "one report value, two demand values")
            store[key] = (_snapshot(report_value), frozen_demand)
        self._entries = store

    def decode(self, report_value: Any) -> Any:
        key = canonical_json(report_value)
        try:
            return _thaw(self._entries[key][1])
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
            return canonical_json(report_value) in self._entries
        except RefusalError:
            return False

    def __iter__(self):
        return iter([_thaw(report) for report, _ in self._entries.values()])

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
            for report, demand in self._entries.values())
        return f"Decoder({{{inner}}})"


@dataclass(frozen=True)
class FactorsResult:
    """Outcome of :func:`factors_finite`.

    Exactly one of ``decoder`` / ``obstruction`` is present (empty
    carrier: vacuous decoder, ``vacuous=True``, no obstruction).
    ``obstruction`` is finite-checked.  The decoder was independently
    revalidated against every carrier element before success.

    The invariants are enforced at construction
    (``invalid-factors-result``), so a hand-built result cannot claim
    ``factors=True`` with an obstruction, ``factors=False`` with a
    decoder, both, neither, or a ``vacuous`` flag inconsistent with the
    decoder: ``factors``/``vacuous`` are exact bools, a factoring result
    carries a :class:`Decoder` and no obstruction/pair, a non-factoring
    result carries a :class:`CheckedObstructionRecord` and an
    ``obstruction_pair`` canonically equal to its distinct witnesses,
    and ``vacuous`` holds exactly for the empty decoder.
    """

    factors: bool
    decoder: Optional[Decoder] = None
    obstruction_pair: Optional[tuple] = None
    obstruction: Optional[CheckedObstructionRecord] = None
    vacuous: bool = False

    def __post_init__(self) -> None:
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
            if self.obstruction_pair is not None:
                refuse("factors=True takes no obstruction_pair")
            if self.vacuous != (len(self.decoder) == 0):
                refuse("vacuous holds exactly for the empty decoder")
            return
        if self.vacuous:
            refuse("a non-factoring result is not vacuous")
        if not isinstance(self.obstruction, CheckedObstructionRecord):
            refuse("factors=False needs a CheckedObstructionRecord")
        pair = self.obstruction_pair
        if not isinstance(pair, tuple) or len(pair) != 2:
            refuse("factors=False needs an obstruction_pair of two witnesses")
        if not canonical_equal(pair[0], self.obstruction.left) \
                or not canonical_equal(pair[1], self.obstruction.right):
            refuse("obstruction_pair must be the obstruction's witnesses")
        if canonical_equal(pair[0], pair[1]):
            refuse("obstruction witnesses must be distinct")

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

    first_by_report: dict[str, int] = {}
    entries: list[tuple[Any, Any]] = []
    for index, (report_value, demand_value) in enumerate(zip(reports, demands)):
        key = canonical_json(report_value)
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


# ---------------------------------------------------------------------------
# 6. Declared cost account: a vector, plus one declared exact ratio.
#    Declared != measured; shape-complete != verified; a declared ratio
#    is not verified compression and carries different information than
#    the vector (many vectors share one ratio).
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CostVector:
    """Exact nonnegative integer declared costs, kept as a vector.

    No total/order scalar is offered (``noScalar``); the sum exists only
    as the numerator of an explicitly declared ratio.
    """

    adapter: int
    residual: int
    certificate: int
    generator: int
    substitution: int

    def __post_init__(self) -> None:
        for field_name in ("adapter", "residual", "certificate",
                           "generator", "substitution"):
            value = getattr(self, field_name)
            if _int_too_large(value):
                raise RefusalError(
                    "value-too-large",
                    f"{field_name} magnitude bound is "
                    f"{MAX_CANONICAL_INT_BITS} bits")
            if not _is_exact_nonneg_int(value):
                raise RefusalError(f"invalid-cost:{field_name}",
                                   "costs are exact nonnegative ints, "
                                   "never bool/float/negative")
            # Subclass-to-base identification: store the base int.
            object.__setattr__(self, field_name, int(value))

    def as_tuple(self) -> tuple[int, int, int, int, int]:
        return (self.adapter, self.residual, self.certificate,
                self.generator, self.substitution)

    def as_dict(self) -> dict:
        return dict(zip(
            ("adapter", "residual", "certificate", "generator",
             "substitution"), self.as_tuple()))

    def collection_sum_for_ratio(self) -> int:
        """Sum of all five coordinates, for the declared ratio only."""
        return sum(self.as_tuple())


@dataclass(frozen=True)
class CostAccount:
    """Declared cost account for a transport record.

    ``status`` is always ``"declared-not-measured"`` in this module --
    enforced at construction (``invalid-cost-status``), so a hand-built
    account cannot claim measured/verified costs; ``shape_complete``
    reports record shape only and does not verify costs.
    ``presentation`` names the declared presentation the counts are
    relative to; ``denominator`` (when a ratio is taken) is part of that
    presentation, supplied by the caller.  ``vector`` must be a
    :class:`CostVector`, ``presentation`` a nonempty string,
    ``shape_complete`` an exact bool, and ``denominator`` ``None`` or an
    exact positive int within the magnitude bound.
    """

    vector: CostVector
    presentation: str = "caller-declared"
    status: str = "declared-not-measured"
    shape_complete: bool = False
    denominator: Optional[int] = None

    def __post_init__(self) -> None:
        if not isinstance(self.vector, CostVector):
            raise RefusalError("invalid-cost-account",
                               "vector must be a CostVector")
        if self.status != "declared-not-measured" \
                or not isinstance(self.status, str):
            raise RefusalError(
                "invalid-cost-status",
                'status is always "declared-not-measured" in this module')
        if not isinstance(self.presentation, str) or not self.presentation:
            raise RefusalError("invalid-presentation",
                               "presentation must be a nonempty str")
        object.__setattr__(self, "presentation",
                           _check_str(self.presentation))
        object.__setattr__(self, "status", "declared-not-measured")
        if not isinstance(self.shape_complete, bool):
            raise RefusalError("invalid-cost-account",
                               "shape_complete must be an exact bool")
        if self.denominator is not None:
            object.__setattr__(self, "denominator",
                               _check_denominator(self.denominator))

    @property
    def zero_declared(self) -> bool:
        """All declared costs zero.  Does not establish cost-free."""
        return self.vector.collection_sum_for_ratio() == 0


def declared_cost_vector(transport: TransportRecord, *,
                         generator_cost: int = 0,
                         substitution_cost: int = 0) -> CostVector:
    """Declared cost vector of a transport record.

    Available regardless of shape completeness (declared costs of an
    incomplete record are still its declared costs; completeness is
    reported separately, e.g. via :func:`cost_account`).  Invalid cost
    fields refuse.  Nothing here measures or verifies cost.
    """
    if not isinstance(transport, TransportRecord):
        raise RefusalError("invalid-transport", "needs a TransportRecord")
    for stored in (transport._adapter_cost, transport._residual_cost,
                   transport._certificate_cost):
        if isinstance(stored, _InvalidSnapshot) \
                and stored.code == "value-too-large":
            raise RefusalError(
                "value-too-large",
                f"cost magnitude bound is {MAX_CANONICAL_INT_BITS} bits")
    return CostVector(adapter=transport.adapter_cost,
                      residual=transport.residual_cost,
                      certificate=transport.certificate_cost,
                      generator=generator_cost,
                      substitution=substitution_cost)


def cost_vector(transport: TransportRecord, *, generator_cost: int = 0,
                substitution_cost: int = 0) -> CostVector:
    """Alias of :func:`declared_cost_vector` (declared, not verified)."""
    return declared_cost_vector(transport, generator_cost=generator_cost,
                                substitution_cost=substitution_cost)


def cost_account(transport: TransportRecord, *, generator_cost: int = 0,
                 substitution_cost: int = 0,
                 presentation: str = "caller-declared",
                 denominator: Optional[int] = None) -> CostAccount:
    if not isinstance(presentation, str) or not presentation:
        raise RefusalError("invalid-presentation",
                           "presentation must be a nonempty str")
    _check_str(presentation)
    if denominator is not None:
        denominator = _check_denominator(denominator)
    vector = declared_cost_vector(transport, generator_cost=generator_cost,
                                  substitution_cost=substitution_cost)
    return CostAccount(vector=vector, presentation=presentation,
                       shape_complete=transport.shape_complete,
                       denominator=denominator)


def declared_collection_ratio(transport: TransportRecord, denominator: int, *,
                              generator_cost: int = 0,
                              substitution_cost: int = 0) -> Fraction:
    """Declared exact ratio: (adapter+residual+certificate+generator+
    substitution) / caller-supplied ``denominator``, as a ``Fraction``.

    The denominator is part of the declared presentation; the ratio is
    not verified compression and does not encode the cost vector.
    Refuses a denominator that is not an exact positive int
    (``invalid-denominator``) or beyond the magnitude bound
    (``value-too-large``).
    """
    denominator = _check_denominator(denominator)
    vector = declared_cost_vector(transport, generator_cost=generator_cost,
                                  substitution_cost=substitution_cost)
    return Fraction(vector.collection_sum_for_ratio(), denominator)


def collection_ratio(transport: TransportRecord, denominator: int, *,
                     generator_cost: int = 0,
                     substitution_cost: int = 0) -> Fraction:
    """Alias of :func:`declared_collection_ratio`."""
    return declared_collection_ratio(
        transport, denominator, generator_cost=generator_cost,
        substitution_cost=substitution_cost)


def declared_ratio_exact(transport: TransportRecord, denominator: int, *,
                         generator_cost: int = 0,
                         substitution_cost: int = 0) -> list[int]:
    """``[numerator, denominator]`` of the declared ratio, reduced."""
    ratio = declared_collection_ratio(
        transport, denominator, generator_cost=generator_cost,
        substitution_cost=substitution_cost)
    return [ratio.numerator, ratio.denominator]


def ratio_exact(transport: TransportRecord, denominator: int, *,
                generator_cost: int = 0,
                substitution_cost: int = 0) -> list[int]:
    """Alias of :func:`declared_ratio_exact`."""
    return declared_ratio_exact(transport, denominator,
                                generator_cost=generator_cost,
                                substitution_cost=substitution_cost)
