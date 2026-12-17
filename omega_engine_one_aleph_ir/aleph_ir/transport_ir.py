"""Seam-aware transport records for the Aleph IR.

AuthorityEffect: None.  This module records and checks the *shape* of
transport evidence; it grants no authority, runs no Lean, and proves no
equivalence.  A record with no refusals is complete as a record, nothing
more: the replay/axiom/environment fields it carries are claims supplied
by a producer, rechecked here only for internal completeness.

Provenance of ideas (semantics reimplemented here, no Lean code copied):

* ANA-666 ``ComponentBoundary`` (``lean4/ComponentBoundary.lean``) and its
  Consolidation extension: flattening/display joins component text and
  forgets quoting and boundaries, so ``A.B.C`` (three components) and
  ``A.«B.C»`` (two components, second quoted) collide in display while
  parent, arity, and last component each separate them.  Hence
  :class:`DeclIdentity` keys on components + quoting + ``exact_key`` and
  treats display as a report only.  ``Component``/``display``/``parent``/
  ``stable`` are reused from ``aleph_ir.component_boundary``, not
  duplicated.
* ``One.Kernel`` (IR-1): the obstruction ``O pi need a b`` is equal report
  with unequal demand; ``Factors`` is decodability of demand from report;
  ``Joint pi need x = (pi x, need x)`` is the least distinguishing repair;
  a report's decodability content is its kernel pattern; the empty source
  has neither an O pair nor a decoder.  Hence :class:`ObstructionRecord`,
  :func:`kernel_pattern`, :func:`joint_pattern`, :func:`factors_finite`,
  and the empty-carrier fence.
* ``One.Fence``: the empty carrier carries no witness.  Hence no
  obstruction and no factors claim is minted from an empty carrier.
* ``One.Transport`` / ``One.TOEV0``: residuals are explicit data left over
  after transport, and loss routes to an obstruction taxonomy rather than
  being silently absorbed.  Hence ``residuals=None`` (undeclared) is
  refused while ``residuals=()`` (declared: none) is not, and
  :func:`route_failed_transport` turns a refused transport plus a finite
  O witness into an :class:`ObstructionRecord`.
* ``One.Erasure.Boundary.noScalar``: no scalar faithfully encodes a
  multi-coordinate cost order.  Hence costs stay a vector
  (:class:`CostVector`); the only scalar produced is an explicitly
  declared exact ratio against a supplied denominator.
* ``One.Capacity``: cost is relative to a declared presentation, and
  zero cost needs anti-smuggling clauses.  Hence an identity transport
  (``src == dst``) is allowed only with ``adapter_tree=None`` -- a
  non-identity adapter on identical endpoints would smuggle a loop past
  the record -- and a distinct-endpoint transport may not claim an
  identity adapter.

Conventions shared with the existing estate: hashes index, they never
prove equivalence (a law-fingerprint match is ``candidate`` only);
``environment_kind`` must be exactly ``full-environment-manifest`` (a
partial replay fingerprint never establishes environment identity, cf.
``aleph_ir.schemas``); exact integers / ``Fraction`` only -- floats are
refused everywhere, including inside trees; fail closed: anything
unrecognized is a refusal, never a guess.

Pin for the estate this was written against:
``93bb1b931103e483e50c385f448a72ea869d601d``.
"""
from __future__ import annotations

import hashlib
import json
import re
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
    "canonicalize",
    "canonical_json",
    "DeclIdentity",
    "display_collision",
    "find_display_collisions",
    "identity_from_display",
    "LawFingerprint",
    "law_candidate_match",
    "TransportRecord",
    "RELATIONS",
    "DIRECTIONS",
    "FULL_ENVIRONMENT_KIND",
    "ObstructionRecord",
    "make_obstruction",
    "route_failed_transport",
    "MAX_FINITE_CARRIER",
    "kernel_pattern",
    "joint_pattern",
    "meet_partitions",
    "FactorsResult",
    "factors_finite",
    "CostVector",
    "cost_vector",
    "collection_ratio",
    "ratio_exact",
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

_HEX64 = re.compile(r"^[0-9a-f]{64}$")


class RefusalError(ValueError):
    """A fail-closed refusal with a stable machine-readable ``code``."""

    def __init__(self, code: str, detail: str = ""):
        self.code = code
        super().__init__(f"{code}: {detail}" if detail else code)


# ---------------------------------------------------------------------------
# Canonicalization: exact data only.  Tuples become lists, dict keys are
# sorted by the JSON dump, Fraction is tagged, floats are refused.
# ---------------------------------------------------------------------------

def canonicalize(obj: Any) -> Any:
    """Canonical JSON-able form of exact data, or ``RefusalError``.

    Accepts ``None``, ``bool``, ``str``, ``int``, ``Fraction`` (tagged
    ``["fraction", num, den]``), lists/tuples, and dicts with string keys.
    Refuses floats (exactness fence), sets, and every other type: a tree
    this module cannot canonicalize is a tree it will not hash or compare.
    """
    if obj is None or isinstance(obj, (bool, str)):
        return obj
    if isinstance(obj, float):
        raise RefusalError("float-refused", repr(obj))
    if isinstance(obj, int):
        return obj
    if isinstance(obj, Fraction):
        return ["fraction", obj.numerator, obj.denominator]
    if isinstance(obj, (list, tuple)):
        return [canonicalize(item) for item in obj]
    if isinstance(obj, dict):
        out = {}
        for key, value in obj.items():
            if not isinstance(key, str):
                raise RefusalError("non-string-key", repr(key))
            out[key] = canonicalize(value)
        return out
    raise RefusalError("uncanonicalizable", type(obj).__name__)


def canonical_json(obj: Any) -> str:
    return json.dumps(canonicalize(obj), sort_keys=True,
                      separators=(",", ":"), ensure_ascii=False)


def _sha256_versioned(prefix: str, payload: Any) -> str:
    preimage = prefix + "\n" + canonical_json(payload)
    return hashlib.sha256(preimage.encode("utf-8")).hexdigest()


def _canon_equal(left: Any, right: Any) -> bool:
    return canonical_json(left) == canonical_json(right)


def _is_exact_nonneg_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


# ---------------------------------------------------------------------------
# 1. Seam-aware declaration identity.
# ---------------------------------------------------------------------------

def _check_components(value: Any, what: str) -> tuple[Component, ...]:
    if not isinstance(value, tuple):
        raise RefusalError("invalid-components",
                           f"{what} must be a tuple of Component")
    for component in value:
        if not isinstance(component, Component):
            raise RefusalError("invalid-components",
                               f"{what} holds a non-Component: {component!r}")
        if not isinstance(component.text, str) or component.text == "":
            raise RefusalError("invalid-components",
                               f"{what} component text must be a nonempty str")
        if not isinstance(component.quoted, bool):
            raise RefusalError("invalid-components",
                               f"{what} component quoted must be a bool")
    return value


@dataclass(frozen=True)
class DeclIdentity:
    """Identity of a declaration: module + name components, plus exact key.

    ``module`` and ``name`` are tuples of the shared
    ``component_boundary.Component`` so quoting/boundaries survive.
    ``exact_key`` is the producer's exact-content key for the declaration
    (e.g. the index's ``exact_key`` column); ``None`` means unrecorded,
    which is a distinct identity state from any recorded key, never a
    wildcard.  Display/flatten is a report only and is never identity.
    """

    module: tuple[Component, ...]
    name: tuple[Component, ...]
    exact_key: Optional[str] = None

    def __post_init__(self) -> None:
        _check_components(self.module, "module")
        _check_components(self.name, "name")
        if not self.name:
            raise RefusalError("invalid-components", "name must be nonempty")
        if self.exact_key is not None and (
                not isinstance(self.exact_key, str) or self.exact_key == ""):
            raise RefusalError("invalid-exact-key",
                               "exact_key must be None or a nonempty str")

    @property
    def components(self) -> tuple[Component, ...]:
        return self.module + self.name

    def flatten(self) -> str:
        """Dot-joined display of all components.  Report only."""
        return display(self.components)

    # ``display`` as a method name would shadow the reused function inside
    # the class body only; keep one obvious spelling plus an alias.
    def display_text(self) -> str:
        return self.flatten()

    def module_display(self) -> str:
        return display(self.module)

    def name_display(self) -> str:
        return display(self.name)

    def identity_key(self) -> tuple:
        """Structured identity: components with quoting, split, exact key.

        Two identities with equal display but different boundaries,
        quoting, module/name split, or exact key have different keys.
        """
        return (
            tuple((c.text, c.quoted) for c in self.module),
            tuple((c.text, c.quoted) for c in self.name),
            self.exact_key,
        )

    def identity_digest(self) -> str:
        return _sha256_versioned("decl-identity/v1", self.identity_key())

    def repair_datum(self) -> tuple:
        """The ComponentBoundary repair triple for a display collision.

        ``(parent display, arity, last component)``: under a display
        collision any one of the three separates the pair (Consolidation
        ``distinctions``); carrying all three makes the separation
        checkable without re-deriving it.  Report data, not identity.
        """
        components = self.components
        last = components[-1]
        return (display(parent(components)), len(components),
                (last.text, last.quoted))

    def stable_with(self, other: "DeclIdentity") -> bool:
        """Iterated-parent display agreement (``component_boundary.stable``)
        plus exact-key agreement.  Stability of reports alone never
        overrides a differing exact key."""
        return (self.exact_key == other.exact_key
                and stable(self.components, other.components))


def display_collision(left: DeclIdentity, right: DeclIdentity) -> bool:
    """Equal display, unequal identity: the ComponentBoundary collision."""
    return (left.flatten() == right.flatten()
            and left.identity_key() != right.identity_key())


def find_display_collisions(
        identities: Iterable[DeclIdentity]) -> tuple[tuple[DeclIdentity, DeclIdentity], ...]:
    """All display-colliding, identity-distinct pairs, in input order."""
    items = list(identities)
    pairs = []
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            if display_collision(items[i], items[j]):
                pairs.append((items[i], items[j]))
    return tuple(pairs)


def identity_from_display(display_text: str) -> DeclIdentity:
    """Refused, always: a display has forgotten boundaries and quoting.

    ``"A.B.C"`` is the display of both ``A.B.C`` and ``A.«B.C»`` (and of
    other splits), so minting an identity from it would guess the seams.
    Producers must supply components (and the exact key) explicitly.
    """
    raise RefusalError(
        "display-only-identity-refused",
        f"cannot recover component boundaries/quoting from {display_text!r}")


# ---------------------------------------------------------------------------
# 2. Law fingerprints: candidate generation only, never equivalence.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LawFingerprint:
    """Versioned hash of a law instance's identifying data.

    Preimage ``law-fp/v1`` over canonical JSON of law, relation,
    direction, restrictions (sorted), subject components (with quoting
    and exact key), and the canonicalized substitution signature.
    Equality of fingerprints yields a *candidate* pair for checking --
    hashes index, they never prove equivalence -- so the only match
    vocabulary is ``candidate`` / ``no-candidate``.
    """

    law: str
    relation: Optional[str]
    direction: str
    restrictions: tuple = ()
    subject_components: tuple[Component, ...] = ()
    subject_exact_key: Optional[str] = None
    substitution_signature: Any = None

    #: The strongest status a fingerprint match can ever carry.
    match_status_vocabulary = ("candidate", "no-candidate")

    def __post_init__(self) -> None:
        if not isinstance(self.law, str) or not self.law:
            raise RefusalError("invalid-law", "law must be a nonempty str")
        if self.relation is not None and (
                not isinstance(self.relation, str) or not self.relation):
            raise RefusalError("invalid-relation",
                               "relation must be None or a nonempty str")
        if not isinstance(self.direction, str) or not self.direction:
            raise RefusalError("invalid-direction",
                               "direction must be a nonempty str")
        if not isinstance(self.restrictions, tuple):
            raise RefusalError("invalid-restrictions",
                               "restrictions must be a tuple")
        _check_components(self.subject_components, "subject")
        if not self.subject_components:
            raise RefusalError("invalid-components",
                               "subject_components must be nonempty")
        if self.subject_exact_key is not None and (
                not isinstance(self.subject_exact_key, str)
                or not self.subject_exact_key):
            raise RefusalError("invalid-exact-key",
                               "subject_exact_key must be None or nonempty str")
        # Canonicalize eagerly so floats/uncanonicalizable data refuse at
        # construction, and store the canonical form so later mutation of
        # a caller-held dict/list cannot move the fingerprint.
        object.__setattr__(
            self, "restrictions",
            tuple(sorted((canonicalize(r) for r in self.restrictions),
                         key=lambda r: canonical_json(r))))
        object.__setattr__(self, "substitution_signature",
                           canonicalize(self.substitution_signature))

    @classmethod
    def of_subject(cls, *, law: str, relation: Optional[str], direction: str,
                   subject: DeclIdentity, restrictions: tuple = (),
                   substitution_signature: Any = None) -> "LawFingerprint":
        return cls(law=law, relation=relation, direction=direction,
                   restrictions=restrictions,
                   subject_components=subject.components,
                   subject_exact_key=subject.exact_key,
                   substitution_signature=substitution_signature)

    def preimage(self) -> dict:
        return {
            "law": self.law,
            "relation": self.relation,
            "direction": self.direction,
            "restrictions": list(self.restrictions),
            "subject_components": [[c.text, c.quoted]
                                   for c in self.subject_components],
            "subject_exact_key": self.subject_exact_key,
            "substitution_signature": self.substitution_signature,
        }

    def fingerprint(self) -> str:
        return _sha256_versioned("law-fp/v1", self.preimage())

    def match_status(self, other: "LawFingerprint") -> str:
        return law_candidate_match(self, other)


def law_candidate_match(left: LawFingerprint, right: LawFingerprint) -> str:
    """``candidate`` iff fingerprints agree, else ``no-candidate``.

    Candidate means "worth sending to a checker"; it is not equivalence,
    not definitional equality, and carries no verified claim.
    """
    if not isinstance(left, LawFingerprint) or not isinstance(right, LawFingerprint):
        raise RefusalError("invalid-fingerprint",
                           "law_candidate_match needs LawFingerprint values")
    return "candidate" if left.fingerprint() == right.fingerprint() else "no-candidate"


# ---------------------------------------------------------------------------
# 3. Transport records: completeness is a refusal taxonomy, fail closed.
# ---------------------------------------------------------------------------

def _is_identity_adapter(tree: Any) -> bool:
    """Explicit identity markers an adapter tree might claim."""
    if tree == "identity":
        return True
    try:
        canon = canonicalize(tree)
    except RefusalError:
        return False
    return canon in (["identity"], {"tag": "identity"}, {"identity": True})


@dataclass(frozen=True)
class TransportRecord:
    """One claimed transport between two declaration identities.

    Construction is permissive so incomplete evidence can be *recorded*;
    :meth:`refusals` is the taxonomy that decides completeness, and
    ``verified`` holds only when there are no refusals.  ``verified``
    means "this record is complete as evidence shape" -- the replay,
    axiom audit, and environment manifest it cites are producer claims
    that a checker (verify.py) must still discharge.

    Identity rule (decided here): ``src == dst`` (by identity key) is an
    identity transport and is allowed only with ``adapter_tree=None``.
    A non-``None`` adapter between identical endpoints is refused
    (``identity-with-adapter``): a nontrivial loop/automorphism must be
    modeled with a distinct endpoint generation (different exact key) or
    a future relation, not smuggled past an identity record.  Conversely
    distinct endpoints require an adapter, and an explicit identity
    adapter between distinct endpoints is refused.

    ``residuals=None`` means residuals were never declared (refused);
    ``residuals=()`` means declared none.  The distinction is preserved
    in :meth:`content_key`.
    """

    src: DeclIdentity
    dst: DeclIdentity
    relation: str
    direction: str
    adapter_tree: Any = None
    context: tuple = ()          # tuple of (name, type_tree) telescope
    obligations: tuple = ()
    discharged: tuple = ()
    residuals: Optional[tuple] = None
    environment_kind: Optional[str] = None
    toolchain: Optional[str] = None
    replay_passed: bool = False
    axioms: tuple = ()
    adapter_cost: int = 0
    residual_cost: int = 0
    certificate_cost: int = 0

    # -- refusal taxonomy -------------------------------------------------
    def refusals(self) -> tuple[str, ...]:
        codes: list[str] = []

        src_ok = isinstance(self.src, DeclIdentity)
        dst_ok = isinstance(self.dst, DeclIdentity)
        if not src_ok:
            codes.append("invalid-src")
        if not dst_ok:
            codes.append("invalid-dst")
        if self.relation not in RELATIONS:
            codes.append("invalid-relation")
        if self.direction not in DIRECTIONS:
            codes.append("invalid-direction")

        if src_ok and dst_ok:
            identical = self.src.identity_key() == self.dst.identity_key()
            if identical and self.adapter_tree is not None:
                codes.append("identity-with-adapter")
            if not identical and self.adapter_tree is None:
                codes.append("missing-adapter")
            if not identical and self.adapter_tree is not None \
                    and _is_identity_adapter(self.adapter_tree):
                codes.append("identity-adapter-for-distinct-endpoints")
        if self.adapter_tree is not None:
            try:
                canonicalize(self.adapter_tree)
            except RefusalError:
                codes.append("invalid-adapter")

        # Context telescope: (name, type_tree) pairs, unique names.
        if not isinstance(self.context, tuple):
            codes.append("invalid-context")
        else:
            seen_names = set()
            for entry in self.context:
                if not (isinstance(entry, tuple) and len(entry) == 2
                        and isinstance(entry[0], str) and entry[0]):
                    codes.append("invalid-context")
                    break
                if entry[0] in seen_names:
                    codes.append("invalid-context")
                    break
                seen_names.add(entry[0])
                try:
                    canonicalize(entry[1])
                except RefusalError:
                    codes.append("invalid-context")
                    break

        # Obligations: every obligation discharged, nothing extra claimed.
        for field_name, value in (("obligations", self.obligations),
                                  ("discharged", self.discharged)):
            if not isinstance(value, tuple):
                codes.append(f"invalid-{field_name}")
            else:
                try:
                    keys = [canonical_json(item) for item in value]
                except RefusalError:
                    codes.append(f"invalid-{field_name}")
                else:
                    if len(set(keys)) != len(keys):
                        codes.append(f"duplicate-{field_name}")
        if isinstance(self.obligations, tuple) \
                and isinstance(self.discharged, tuple):
            try:
                obligation_keys = {canonical_json(o) for o in self.obligations}
                discharged_keys = {canonical_json(d) for d in self.discharged}
            except RefusalError:
                pass  # already coded invalid above
            else:
                if obligation_keys - discharged_keys:
                    codes.append("undischarged-obligations")
                if discharged_keys - obligation_keys:
                    codes.append("discharged-not-obligated")

        if self.residuals is None:
            codes.append("undeclared-residuals")
        elif not isinstance(self.residuals, tuple):
            codes.append("invalid-residuals")
        else:
            try:
                for residual in self.residuals:
                    canonicalize(residual)
            except RefusalError:
                codes.append("invalid-residuals")

        if self.environment_kind != FULL_ENVIRONMENT_KIND:
            codes.append("environment-not-full-manifest")
        if not isinstance(self.toolchain, str) or not self.toolchain:
            codes.append("missing-toolchain")
        if self.replay_passed is not True:
            codes.append("replay-not-passed")

        if not isinstance(self.axioms, tuple) or any(
                not isinstance(a, str) or not a for a in self.axioms):
            codes.append("invalid-axioms")
        elif any(a == "sorryAx" or a.endswith(".sorryAx") for a in self.axioms):
            codes.append("sorry-axiom")

        for field_name in ("adapter_cost", "residual_cost", "certificate_cost"):
            if not _is_exact_nonneg_int(getattr(self, field_name)):
                codes.append(f"invalid-cost:{field_name}")

        # Deduplicate, preserving taxonomy order.
        return tuple(dict.fromkeys(codes))

    def refusal(self) -> Optional[str]:
        """First refusal code, or ``None`` when the record is complete."""
        codes = self.refusals()
        return codes[0] if codes else None

    def completeness(self) -> dict:
        codes = self.refusals()
        return {
            "complete": not codes,
            "status": "verified" if not codes else "refused",
            "refusals": list(codes),
        }

    @property
    def verified(self) -> bool:
        """Complete as an evidence record: no refusals.  Nothing more."""
        return not self.refusals()

    def content_key(self) -> str:
        """Versioned content address over every field of the record.

        Endpoint identity keys (not displays) are hashed, and
        ``residuals=None`` hashes distinctly from ``residuals=()``.
        Raises ``RefusalError`` if a field is uncanonicalizable (e.g. a
        float cost): such a record gets no content address.
        """
        def endpoint(value: Any) -> Any:
            if isinstance(value, DeclIdentity):
                return value.identity_key()
            return canonicalize(value)

        payload = {
            "src": endpoint(self.src),
            "dst": endpoint(self.dst),
            "relation": self.relation,
            "direction": self.direction,
            "adapter_tree": self.adapter_tree,
            "context": self.context,
            "obligations": self.obligations,
            "discharged": self.discharged,
            "residuals": self.residuals,
            "environment_kind": self.environment_kind,
            "toolchain": self.toolchain,
            "replay_passed": self.replay_passed,
            "axioms": self.axioms,
            "adapter_cost": self.adapter_cost,
            "residual_cost": self.residual_cost,
            "certificate_cost": self.certificate_cost,
        }
        return _sha256_versioned("transport-record/v1", payload)


# ---------------------------------------------------------------------------
# 4. Obstruction records: finite O witnesses.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ObstructionRecord:
    """A finite O witness: equal report, unequal demand (``One.Kernel.O``).

    Construction itself refuses a non-witness: reports that differ
    (``reports-differ``) or demands that agree (``demands-equal``) cannot
    be dressed as an obstruction.  ``demand_class`` names the demand that
    the report fails to carry; ``scope`` names the finite scope the
    witness was checked in; ``transport_content_key`` optionally links
    the failed transport this obstruction explains.
    """

    report_left: Any
    report_right: Any
    demand_left: Any
    demand_right: Any
    demand_class: str
    scope: str
    left: Any = None
    right: Any = None
    transport_content_key: Optional[str] = None

    def __post_init__(self) -> None:
        if not isinstance(self.demand_class, str) or not self.demand_class:
            raise RefusalError("invalid-demand-class",
                               "demand_class must be a nonempty str")
        if not isinstance(self.scope, str) or not self.scope:
            raise RefusalError("invalid-scope", "scope must be a nonempty str")
        if self.transport_content_key is not None and not (
                isinstance(self.transport_content_key, str)
                and _HEX64.match(self.transport_content_key)):
            raise RefusalError("invalid-transport-content-key",
                               "must be None or a sha256 hex digest")
        # Canonicalize eagerly: floats/uncanonicalizable values refuse, and
        # equality below is canonical equality, not object identity.
        for field_name in ("report_left", "report_right", "demand_left",
                           "demand_right", "left", "right"):
            object.__setattr__(self, field_name,
                               canonicalize(getattr(self, field_name)))
        if not _canon_equal(self.report_left, self.report_right):
            raise RefusalError("reports-differ",
                               "an O witness needs equal reports")
        if _canon_equal(self.demand_left, self.demand_right):
            raise RefusalError("demands-equal",
                               "an O witness needs unequal demands")

    def content_key(self) -> str:
        return _sha256_versioned("obstruction-record/v1", {
            "report_left": self.report_left,
            "report_right": self.report_right,
            "demand_left": self.demand_left,
            "demand_right": self.demand_right,
            "demand_class": self.demand_class,
            "scope": self.scope,
            "left": self.left,
            "right": self.right,
            "transport_content_key": self.transport_content_key,
        })


def make_obstruction(*, report_left: Any, report_right: Any,
                     demand_left: Any, demand_right: Any,
                     demand_class: str, scope: str,
                     left: Any = None, right: Any = None,
                     carrier: Optional[Sequence] = None,
                     transport_content_key: Optional[str] = None
                     ) -> ObstructionRecord:
    """Build an :class:`ObstructionRecord`, with the empty-carrier fence.

    When ``carrier`` is supplied it must be nonempty (``empty-carrier``:
    no witness from empty, ``One.Fence``) and, when ``left``/``right``
    are supplied, both must occur in it (``witness-not-in-carrier``).
    """
    if carrier is not None:
        items = list(carrier)
        if not items:
            raise RefusalError("empty-carrier",
                               "no obstruction witness from an empty carrier")
        if len(items) > MAX_FINITE_CARRIER:
            raise RefusalError("carrier-too-large",
                               f"carrier bound is {MAX_FINITE_CARRIER}")
        keys = {canonical_json(item) for item in items}
        for witness in (left, right):
            if witness is not None and canonical_json(witness) not in keys:
                raise RefusalError("witness-not-in-carrier", repr(witness))
    return ObstructionRecord(
        report_left=report_left, report_right=report_right,
        demand_left=demand_left, demand_right=demand_right,
        demand_class=demand_class, scope=scope, left=left, right=right,
        transport_content_key=transport_content_key)


def route_failed_transport(transport: TransportRecord, *,
                           report_left: Any, report_right: Any,
                           demand_left: Any, demand_right: Any,
                           demand_class: str, scope: str,
                           left: Any = None, right: Any = None,
                           carrier: Optional[Sequence] = None
                           ) -> ObstructionRecord:
    """Route a refused transport to an obstruction record explaining it.

    A transport with no refusals has no failure to route
    (``transport-not-failed``).  The O-witness conditions still must hold:
    a refused record plus a non-witness is a refusal, not an obstruction.
    The obstruction links the transport by content key.
    """
    if not isinstance(transport, TransportRecord):
        raise RefusalError("invalid-transport", "needs a TransportRecord")
    if transport.verified:
        raise RefusalError("transport-not-failed",
                           "a complete transport routes to no obstruction")
    return make_obstruction(
        report_left=report_left, report_right=report_right,
        demand_left=demand_left, demand_right=demand_right,
        demand_class=demand_class, scope=scope, left=left, right=right,
        carrier=carrier, transport_content_key=transport.content_key())


# ---------------------------------------------------------------------------
# 5. Finite kernel patterns, Joint (least repair), and Factors.
# ---------------------------------------------------------------------------

def _carrier_items(carrier: Sequence) -> list:
    items = list(carrier)
    if len(items) > MAX_FINITE_CARRIER:
        raise RefusalError("carrier-too-large",
                           f"carrier bound is {MAX_FINITE_CARRIER}")
    keys = [canonical_json(item) for item in items]
    if len(set(keys)) != len(keys):
        raise RefusalError("duplicate-carrier-element",
                           "carrier elements must be canonically distinct")
    return items


def _values_over(items: list, values: Union[Sequence, Callable[[Any], Any]],
                 what: str) -> list:
    if callable(values):
        resolved = [values(item) for item in items]
    else:
        resolved = list(values)
        if len(resolved) != len(items):
            raise RefusalError("values-length-mismatch",
                               f"{what} has {len(resolved)} values for "
                               f"{len(items)} carrier elements")
    for value in resolved:
        canonicalize(value)  # floats / uncanonicalizable values refuse
    return resolved


def kernel_pattern(carrier: Sequence,
                   report: Union[Sequence, Callable[[Any], Any]]
                   ) -> tuple[tuple, ...]:
    """Partition of ``carrier`` by report value (``One.Kernel.kernelPattern``).

    Returns a tuple of tuples of carrier elements, blocks ordered by
    first occurrence and elements in carrier order: the canonical finite
    form of the report's kernel.  The empty carrier's pattern is ``()``;
    that asserts nothing (no witness, no decoder -- see
    :func:`factors_finite`).
    """
    items = _carrier_items(carrier)
    values = _values_over(items, report, "report")
    blocks: dict[str, list] = {}
    order: list[str] = []
    for item, value in zip(items, values):
        key = canonical_json(value)
        if key not in blocks:
            blocks[key] = []
            order.append(key)
        blocks[key].append(item)
    return tuple(tuple(blocks[key]) for key in order)


def joint_pattern(carrier: Sequence,
                  report: Union[Sequence, Callable[[Any], Any]],
                  demand: Union[Sequence, Callable[[Any], Any]]
                  ) -> tuple[tuple, ...]:
    """Kernel pattern of the Joint report ``x |-> (report x, demand x)``.

    This is the least distinguishing repair (``One.Kernel.joint_least``):
    the coarsest partition refining both the report and demand kernels --
    the meet of the two partitions in the refinement order.  It repairs
    exactly the distinctions the demand needs and no others.
    """
    items = _carrier_items(carrier)
    reports = _values_over(items, report, "report")
    demands = _values_over(items, demand, "demand")
    pairs = list(zip(reports, demands))
    return kernel_pattern(items, pairs)


def meet_partitions(left: Sequence[Sequence], right: Sequence[Sequence]
                    ) -> tuple[tuple, ...]:
    """Meet of two partitions of the same carrier, as block intersections.

    Both inputs must partition the same canonically-distinct elements;
    anything else refuses.  Block order follows ``left`` then ``right``.
    """
    def blocks_of(partition: Sequence[Sequence], what: str) -> list[list]:
        blocks = [list(block) for block in partition]
        flat = [item for block in blocks for item in block]
        if any(not block for block in blocks):
            raise RefusalError("invalid-partition", f"{what} has an empty block")
        keys = [canonical_json(item) for item in flat]
        if len(set(keys)) != len(keys):
            raise RefusalError("invalid-partition",
                               f"{what} repeats an element")
        return blocks

    left_blocks = blocks_of(left, "left")
    right_blocks = blocks_of(right, "right")
    left_keys = {canonical_json(i) for b in left_blocks for i in b}
    right_keys = {canonical_json(i) for b in right_blocks for i in b}
    if left_keys != right_keys:
        raise RefusalError("invalid-partition",
                           "partitions cover different carriers")
    if len(left_keys) > MAX_FINITE_CARRIER:
        raise RefusalError("carrier-too-large",
                           f"carrier bound is {MAX_FINITE_CARRIER}")
    result = []
    for left_block in left_blocks:
        left_set = {canonical_json(i) for i in left_block}
        for right_block in right_blocks:
            intersection = tuple(
                item for item in right_block
                if canonical_json(item) in left_set)
            if intersection:
                result.append(intersection)
    return tuple(result)


@dataclass(frozen=True)
class FactorsResult:
    """Outcome of :func:`factors_finite`: a decoder, or an O witness pair.

    Exactly one of ``decoder`` / ``obstruction_pair`` is present.
    ``decoder`` maps report values to demand values; unhashable report
    values are keyed by their canonical JSON (see ``decoder_keys``).
    """

    factors: bool
    decoder: Optional[dict] = None
    obstruction_pair: Optional[tuple] = None
    obstruction: Optional[ObstructionRecord] = None

    def __bool__(self) -> bool:
        return self.factors


def _decoder_key(value: Any) -> Any:
    try:
        hash(value)
    except TypeError:
        return canonical_json(value)
    return value


def factors_finite(carrier: Sequence,
                   report: Union[Sequence, Callable[[Any], Any]],
                   demand: Union[Sequence, Callable[[Any], Any]],
                   *, demand_class: str = "demand",
                   scope: str = "finite-carrier") -> FactorsResult:
    """Does demand factor through report on this finite carrier?

    ``Factors`` (``One.Kernel``) checked exhaustively: either a decoder
    dict with ``decoder[report x] == demand x`` for every carrier element,
    or an obstruction witness pair ``(a, b)`` with equal reports and
    unequal demands (plus the corresponding :class:`ObstructionRecord`).

    The empty carrier refuses (``empty-carrier``): it has no O pair and
    no decoder, so neither outcome may be claimed from it.
    """
    items = _carrier_items(carrier)
    if not items:
        raise RefusalError("empty-carrier",
                           "no factors claim from an empty carrier")
    reports = _values_over(items, report, "report")
    demands = _values_over(items, demand, "demand")

    first_by_report: dict[str, int] = {}
    decoder: dict = {}
    for index, (item, report_value, demand_value) in enumerate(
            zip(items, reports, demands)):
        key = canonical_json(report_value)
        if key not in first_by_report:
            first_by_report[key] = index
            decoder[_decoder_key(report_value)] = demand_value
            continue
        first = first_by_report[key]
        if not _canon_equal(demands[first], demand_value):
            obstruction = make_obstruction(
                report_left=reports[first], report_right=report_value,
                demand_left=demands[first], demand_right=demand_value,
                demand_class=demand_class, scope=scope,
                left=items[first], right=item, carrier=items)
            return FactorsResult(
                factors=False, decoder=None,
                obstruction_pair=(items[first], item),
                obstruction=obstruction)
    return FactorsResult(factors=True, decoder=decoder)


# ---------------------------------------------------------------------------
# 6. Cost account: a vector, plus one explicitly declared exact ratio.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CostVector:
    """Exact nonnegative integer costs, kept as a vector (``noScalar``).

    No total/order scalar is offered: collapsing these coordinates into
    one number would not faithfully reflect their partial order.  The
    single sanctioned scalar is :func:`collection_ratio`, an explicitly
    declared quotient against a supplied denominator.
    """

    adapter: int
    residual: int
    certificate: int
    generator: int
    substitution: int

    def __post_init__(self) -> None:
        for field_name in ("adapter", "residual", "certificate",
                           "generator", "substitution"):
            if not _is_exact_nonneg_int(getattr(self, field_name)):
                raise RefusalError(f"invalid-cost:{field_name}",
                                   "costs are exact nonnegative ints, "
                                   "never bool/float/negative")

    def as_tuple(self) -> tuple[int, int, int, int, int]:
        return (self.adapter, self.residual, self.certificate,
                self.generator, self.substitution)

    def collection_sum_for_ratio(self) -> int:
        """Sum of all five coordinates, for the declared ratio only."""
        return sum(self.as_tuple())


def cost_vector(transport: TransportRecord, *, generator_cost: int = 0,
                substitution_cost: int = 0) -> CostVector:
    """Cost vector of a complete transport plus generator/substitution.

    An incomplete (refused) transport has no cost account
    (``incomplete-transport``): pricing evidence that is not complete
    would launder its refusals into a number.
    """
    if not isinstance(transport, TransportRecord):
        raise RefusalError("invalid-transport", "needs a TransportRecord")
    if not transport.verified:
        raise RefusalError("incomplete-transport",
                           ",".join(transport.refusals()))
    return CostVector(adapter=transport.adapter_cost,
                      residual=transport.residual_cost,
                      certificate=transport.certificate_cost,
                      generator=generator_cost,
                      substitution=substitution_cost)


def collection_ratio(transport: TransportRecord, denominator: int, *,
                     generator_cost: int = 0,
                     substitution_cost: int = 0) -> Fraction:
    """Exact ratio of collection cost to a supplied denominator.

    Numerator: adapter + residual + certificate + generator +
    substitution.  Refuses an incomplete transport, and a denominator
    that is not an exact positive int (zero included).
    """
    if not _is_exact_nonneg_int(denominator) or denominator == 0:
        raise RefusalError("invalid-denominator",
                           "denominator must be an exact positive int")
    vector = cost_vector(transport, generator_cost=generator_cost,
                         substitution_cost=substitution_cost)
    return Fraction(vector.collection_sum_for_ratio(), denominator)


def ratio_exact(transport: TransportRecord, denominator: int, *,
                generator_cost: int = 0,
                substitution_cost: int = 0) -> list[int]:
    """``[numerator, denominator]`` of :func:`collection_ratio`, reduced."""
    ratio = collection_ratio(transport, denominator,
                             generator_cost=generator_cost,
                             substitution_cost=substitution_cost)
    return [ratio.numerator, ratio.denominator]
