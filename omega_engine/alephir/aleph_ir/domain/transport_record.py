"""Transport and obstruction records (domain). Layer: domain. Owns TransportRecord, ObstructionRecord and their checked mint gate. Does NOT run any checker; checked records are minted only by transport_finite from an actual finite evaluation.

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


from .transport_canonical import DIRECTIONS, FULL_ENVIRONMENT_KIND, MISSING, RELATIONS, RefusalError, _CHECKED_MINT, _FrozenSnapshot, _HEX64, _InvalidSnapshot, _canon_dict, _carrier_items, _check_nonempty_str, _digest_canonical, _is_exact_nonneg_int, _prop, _set, _snapshot, _snapshot_or_invalid, _thaw, _thaw_field, _unfreeze, canonical_json, canonicalize
from .transport_identity import DeclIdentity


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


class TransportRecord(_FrozenSnapshot):
    """One claimed transport between two declaration identities.

    Construction is permissive so incomplete evidence can be recorded;
    :meth:`refusals` decides shape completeness (never "verified":
    claims remain caller-asserted, checked status unresolved).
    Distinct endpoints require an adapter; identical endpoints with an
    adapter record a claimed endomorphism, distinct endpoints with an
    identity-shaped adapter a claimed rename -- shape refutes neither.
    ``residuals=None`` undeclared (refused) vs ``()`` declared none;
    costs likewise ``None`` undeclared vs declared zero.  Immutable
    snapshots; properties return fresh copies.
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
                 axioms: Any = (), adapter_cost: Any = None,
                 residual_cost: Any = None, certificate_cost: Any = None):
        # DeclIdentity endpoints are already immutable; anything else
        # is snapshotted so later mutation cannot move the record.
        # Costs default None = undeclared (refused), distinct from
        # declared zero -- as residuals None vs ().
        snap = _snapshot_or_invalid
        _set(self,
             _src=src if isinstance(src, DeclIdentity) else snap(src),
             _dst=dst if isinstance(dst, DeclIdentity) else snap(dst),
             _relation=snap(relation), _direction=snap(direction),
             _adapter=None if adapter_tree is None else snap(adapter_tree),
             _context=snap(context), _obligations=snap(obligations),
             _discharged=snap(discharged),
             _residuals=None if residuals is None else snap(residuals),
             _environment_kind=snap(environment_kind),
             _toolchain=snap(toolchain),
             _replay_claimed=snap(replay_claimed), _axioms=snap(axioms),
             _adapter_cost=snap(adapter_cost),
             _residual_cost=snap(residual_cost),
             _certificate_cost=snap(certificate_cost))

    # Field access: fresh copies; mutation cannot move the record.
    src = _prop("_src", lambda v: v if isinstance(v, DeclIdentity)
                else _thaw_field(v))
    dst = _prop("_dst", lambda v: v if isinstance(v, DeclIdentity)
                else _thaw_field(v))
    adapter_tree = _prop("_adapter",
                         lambda v: None if v is None else _thaw_field(v))
    residuals = _prop("_residuals",
                      lambda v: None if v is None else _thaw_field(v))
    for _name in ("relation", "direction", "context", "obligations",
                  "discharged", "environment_kind", "toolchain",
                  "replay_claimed", "axioms", "adapter_cost",
                  "residual_cost", "certificate_cost"):
        locals()[_name] = _prop("_" + _name, _thaw_field)
    del _name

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
            value = getattr(self, field_name)
            if value is None:
                codes.append(f"undeclared-cost:{field_name}")
            elif not _is_exact_nonneg_int(value):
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

    _FIELDS = ("relation", "direction", "context", "obligations",
               "discharged", "environment_kind", "toolchain",
               "replay_claimed", "axioms", "adapter_cost",
               "residual_cost", "certificate_cost")

    def _exact_key(self) -> Optional[tuple]:
        """Exact preimage over stored snapshots; ``None`` if any field
        was inadmissible (no exact key, no content address).  Endpoint
        identity is tagged, so a snapshot tuple value equal to an
        ``identity_key()`` never conflates with a DeclIdentity."""
        def endpoint(value: Any) -> Optional[tuple]:
            if isinstance(value, DeclIdentity):
                return ("decl-identity", value.identity_key())
            if isinstance(value, _InvalidSnapshot):
                return None
            return ("snapshot", value)

        fields = (endpoint(self._src), endpoint(self._dst),
                  self._relation, self._direction, self._adapter,
                  self._context, self._obligations, self._discharged,
                  self._residuals, self._environment_kind,
                  self._toolchain, self._replay_claimed, self._axioms,
                  self._adapter_cost, self._residual_cost,
                  self._certificate_cost)
        if fields[0] is None or fields[1] is None or any(
                isinstance(f, _InvalidSnapshot) for f in fields[2:]):
            return None
        return fields

    def content_key(self) -> str:
        """Versioned content address (``transport-record/v2``) over
        every field, built from stored snapshots so separately
        admissible fields stay addressable assembled.  Raises
        ``not-content-addressable`` only for an inadmissible field.
        The key indexes the record; it proves nothing about its claims.
        """
        if self._exact_key() is None:
            raise RefusalError("not-content-addressable",
                               "a field was inadmissible")
        def endpoint(value: Any) -> Any:
            return canonicalize(value.identity_key()) \
                if isinstance(value, DeclIdentity) else _unfreeze(value)

        def field(value: Any) -> Any:
            return ["none", None] if value is None else _unfreeze(value)

        return _digest_canonical("transport-record/v2", _canon_dict({
            "src": endpoint(self._src), "dst": endpoint(self._dst),
            "adapter_tree": field(self._adapter),
            "residuals": field(self._residuals),
            **{name: _unfreeze(getattr(self, "_" + name))
               for name in self._FIELDS},
        }))

    def __eq__(self, other: Any) -> bool:
        """Exact preimage equality.  An inadmissible record has no
        exact key and compares equal only to itself (identity): two
        distinct inadmissible records are never equal for sharing
        refusals, and a digest collision makes nothing equal."""
        if self is other:
            return True
        if type(other) is not TransportRecord:
            return NotImplemented
        left, right = self._exact_key(), other._exact_key()
        return left is not None and left == right

    __hash__ = None  # type: ignore[assignment]

    def __repr__(self) -> str:
        return (f"TransportRecord(status="
                f"{'shape-complete' if self.shape_complete else 'refused'})")


def _check_demand_scope(demand_class: Any, scope: Any,
                        transport_content_key: Any) -> tuple:
    """Validated (demand_class, scope) as base strings.  Both are
    caller labels; neither binds maps or endpoints to a transport."""
    demand_class = _check_nonempty_str(
        demand_class, "invalid-demand-class", "demand_class")
    scope = _check_nonempty_str(scope, "invalid-scope", "scope")
    if transport_content_key is not None and not (
            isinstance(transport_content_key, str)
            and _HEX64.match(transport_content_key)):
        raise RefusalError("invalid-transport-content-key",
                           "must be None or a sha256 hex digest")
    return demand_class, scope


def _witness_snapshot(value: Any) -> Any:
    """Snapshot a witness, preserving MISSING vs None distinction."""
    if value is MISSING:
        return ("missing",)
    return _snapshot(value)


def _witness_thaw(frozen: Any) -> Any:
    if frozen == ("missing",):
        return MISSING
    return _thaw(frozen)


class ObstructionRecord(_FrozenSnapshot):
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
        demand_class, scope = _check_demand_scope(
            demand_class, scope, transport_content_key)
        _set(self, _report_left=_snapshot(report_left),
             _report_right=_snapshot(report_right),
             _demand_left=_snapshot(demand_left),
             _demand_right=_snapshot(demand_right),
             _left=_witness_snapshot(left), _right=_witness_snapshot(right),
             _demand_class=demand_class, _scope=scope,
             _transport_content_key=transport_content_key)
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

    report_left = _prop("_report_left", _thaw)
    report_right = _prop("_report_right", _thaw)
    demand_left = _prop("_demand_left", _thaw)
    demand_right = _prop("_demand_right", _thaw)
    demand_class = _prop("_demand_class")
    scope = _prop("_scope")
    left = _prop("_left", _witness_thaw)
    right = _prop("_right", _witness_thaw)
    transport_content_key = _prop("_transport_content_key")

    def _exact_key(self) -> tuple:
        return (self._report_left, self._report_right, self._demand_left,
                self._demand_right, self._demand_class, self._scope,
                self._left, self._right, self._transport_content_key)

    def content_key(self) -> str:
        def witness(frozen: Any) -> Any:
            # Tuple wrappers keep MISSING distinct from every present
            # value, including a present ("missing",) tuple.
            return canonicalize(("missing",)) if frozen == ("missing",) \
                else ["tuple", [["str", "present"], _unfreeze(frozen)]]

        return _digest_canonical("obstruction-record/v2", _canon_dict({
            "status": canonicalize(self.status),
            "report_left": _unfreeze(self._report_left),
            "report_right": _unfreeze(self._report_right),
            "demand_left": _unfreeze(self._demand_left),
            "demand_right": _unfreeze(self._demand_right),
            "demand_class": canonicalize(self._demand_class),
            "scope": canonicalize(self._scope),
            "left": witness(self._left), "right": witness(self._right),
            "transport_content_key": canonicalize(
                self._transport_content_key),
        }))

    def __eq__(self, other: Any) -> bool:
        if type(other) is not ObstructionRecord:
            return NotImplemented
        return self._exact_key() == other._exact_key()

    def __hash__(self) -> int:
        return hash(self._exact_key())

    def __repr__(self) -> str:
        return (f"ObstructionRecord(status='claimed', "
                f"demand_class={self._demand_class!r}, scope={self._scope!r})")


class CheckedObstructionRecord(_FrozenSnapshot):
    """A **finite-checked** O witness (``AlephCore.Kernel.Cert`` shape).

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
        demand_class, scope = _check_demand_scope(
            demand_class, scope, transport_content_key)
        _set(self, _left=_snapshot(left), _right=_snapshot(right),
             _report=_snapshot(report_value),
             _demand_left=_snapshot(demand_left),
             _demand_right=_snapshot(demand_right),
             _carrier=tuple(_snapshot(item) for item in carrier),
             _demand_class=demand_class, _scope=scope,
             _transport_content_key=transport_content_key)

    left = _prop("_left", _thaw)
    right = _prop("_right", _thaw)
    report_value = _prop("_report", _thaw)
    report_left = _prop("_report", _thaw)
    report_right = _prop("_report", _thaw)
    demand_left = _prop("_demand_left", _thaw)
    demand_right = _prop("_demand_right", _thaw)
    carrier = _prop("_carrier", lambda frozen: tuple(
        _thaw(item) for item in frozen))
    demand_class = _prop("_demand_class")
    scope = _prop("_scope")
    transport_content_key = _prop("_transport_content_key")

    def _exact_key(self) -> tuple:
        return (self._left, self._right, self._report, self._demand_left,
                self._demand_right, self._carrier, self._demand_class,
                self._scope, self._transport_content_key)

    def content_key(self) -> str:
        return _digest_canonical("checked-obstruction/v1", _canon_dict({
            "status": canonicalize(self.status),
            "left": _unfreeze(self._left), "right": _unfreeze(self._right),
            "report_value": _unfreeze(self._report),
            "demand_left": _unfreeze(self._demand_left),
            "demand_right": _unfreeze(self._demand_right),
            "carrier": ["list", [_unfreeze(i) for i in self._carrier]],
            "demand_class": canonicalize(self._demand_class),
            "scope": canonicalize(self._scope),
            "transport_content_key": canonicalize(
                self._transport_content_key),
        }))

    def __eq__(self, other: Any) -> bool:
        if type(other) is not CheckedObstructionRecord:
            return NotImplemented
        return self._exact_key() == other._exact_key()

    def __hash__(self) -> int:
        return hash(self._exact_key())

    def __repr__(self) -> str:
        return (f"CheckedObstructionRecord(status='checked-finite', "
                f"left={self.left!r}, right={self.right!r})")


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
        keys = {_snapshot(item) for item in items}
        for witness in (left, right):
            if _snapshot(witness) not in keys:
                raise RefusalError("witness-not-in-carrier",
                                   type(witness).__name__)
    return ObstructionRecord(
        report_left=report_left, report_right=report_right,
        demand_left=demand_left, demand_right=demand_right,
        demand_class=demand_class, scope=scope, left=left, right=right,
        transport_content_key=transport_content_key)
