"""Transport declaration identity and structural law signatures (domain). Layer: domain. Owns DeclIdentity, law fingerprints and display-collision checks. Does NOT do I/O or checking.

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


from .transport_canonical import RefusalError, _FrozenSnapshot, _canon_dict, _check_components, _check_nonempty_str, _check_str, _digest_canonical, _prop, _set, _snapshot, _thaw, _unfreeze, canonicalize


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
        # Subclass-to-base identification, stored as such: plain tuples
        # of Components with base-str text, base-str exact_key.
        for field_name in ("module", "name"):
            object.__setattr__(self, field_name, tuple(
                Component(_check_str(c.text), c.quoted)
                for c in getattr(self, field_name)))
        if self.exact_key is not None:
            object.__setattr__(self, "exact_key", _check_nonempty_str(
                self.exact_key, "invalid-exact-key", "exact_key"))

    @property
    def components(self) -> tuple[Component, ...]:
        return self.module + self.name

    def flatten(self) -> str:
        """Dot-joined display of all components.  Report only."""
        return display(self.components)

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
        return _digest_canonical("decl-identity/v2",
                                 canonicalize(self.identity_key()))

    def repair_datum(self) -> tuple:
        """``(parent display, arity, last component)``: a **partial**
        separator, not identity reconstruction.  It separates the
        classic ``A.B.C`` vs ``A.«B.C»`` collision but not module/name
        split, non-last quoting, exact-key, or parent-display
        collisions.  Report data only."""
        components = self.components
        last = components[-1]
        return (display(parent(components)), len(components),
                (last.text, last.quoted))

    def stable_with(self, other: "DeclIdentity") -> bool:
        """Boundary-preserving stability: exact key plus iterated
        parent-display agreement of module and of name separately, so
        module ``X``/name ``Y.Z`` is not stable with module ``X.Y``/
        name ``Z``.  Still weaker than identity (quoting of equal text
        is forgotten); use ``==``/``identity_key()`` for identity."""
        if not isinstance(other, DeclIdentity):
            raise RefusalError("invalid-identity",
                               "stable_with needs a DeclIdentity")
        return (self.exact_key == other.exact_key
                and stable(self.module, other.module)
                and stable(self.name, other.name))

    def flattened_stable_with(self, other: "DeclIdentity") -> bool:
        """Weaker flattened predicate: exact key plus parent-display
        agreement of the flattened component sequence.  Forgets the
        module/name split and quoting; not identity stability."""
        if not isinstance(other, DeclIdentity):
            raise RefusalError("invalid-identity",
                               "flattened_stable_with needs a DeclIdentity")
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


def _check_law_fields(law: Any, relation: Any, direction: Any) -> tuple:
    """Validated (law, relation, direction) as base strings."""
    return (
        _check_nonempty_str(law, "invalid-law", "law"),
        None if relation is None else _check_nonempty_str(
            relation, "invalid-relation", "relation"),
        _check_nonempty_str(direction, "invalid-direction", "direction"),
    )


def _snapshot_restrictions(restrictions: Any) -> tuple:
    if not isinstance(restrictions, tuple):
        raise RefusalError("invalid-restrictions",
                           "restrictions must be a tuple")
    frozen = [_snapshot(item) for item in restrictions]
    frozen.sort(key=lambda f: json.dumps(_unfreeze(f), sort_keys=True))
    return tuple(frozen)


class StructuralLawSignature(_FrozenSnapshot):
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
        law, relation, direction = _check_law_fields(
            law, relation, direction)
        _set(self, _law=law, _relation=relation, _direction=direction,
             _restrictions=_snapshot_restrictions(restrictions),
             _substitution=_snapshot(substitution_signature))

    law = _prop("_law")
    relation = _prop("_relation")
    direction = _prop("_direction")
    restrictions = _prop(
        "_restrictions", lambda frozen: tuple(_thaw(i) for i in frozen))
    substitution_signature = _prop("_substitution", _thaw)

    def preimage(self) -> dict:
        return {
            "law": self._law,
            "relation": self._relation,
            "direction": self._direction,
            "restrictions": [_thaw(item) for item in self._restrictions],
            "substitution_signature": _thaw(self._substitution),
        }

    def _exact_key(self) -> tuple:
        """Exact structural preimage (stored snapshots, no digest)."""
        return (self._law, self._relation, self._direction,
                self._restrictions, self._substitution)

    def signature(self) -> str:
        """Digest index of the preimage; equality is exact, below."""
        return _digest_canonical("structural-law-sig/v1", _canon_dict({
            "law": canonicalize(self._law),
            "relation": canonicalize(self._relation),
            "direction": canonicalize(self._direction),
            "restrictions": ["list", [_unfreeze(r)
                                      for r in self._restrictions]],
            "substitution_signature": _unfreeze(self._substitution),
        }))

    def match_status(self, other: "StructuralLawSignature") -> str:
        if not isinstance(other, StructuralLawSignature):
            raise RefusalError("invalid-signature",
                               "match_status needs a StructuralLawSignature")
        return ("candidate" if self._exact_key() == other._exact_key()
                else "no-candidate")

    def __eq__(self, other: Any) -> bool:
        if type(other) is not StructuralLawSignature:
            return NotImplemented
        return self._exact_key() == other._exact_key()

    def __hash__(self) -> int:
        return hash(self._exact_key())

    def __repr__(self) -> str:
        return (f"StructuralLawSignature(law={self._law!r}, "
                f"relation={self._relation!r}, direction={self._direction!r})")


class LawFingerprint(_FrozenSnapshot):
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
        _set(self, _subject=subject, _structural=StructuralLawSignature(
            law=law, relation=relation, direction=direction,
            restrictions=restrictions,
            substitution_signature=substitution_signature))

    @classmethod
    def of_subject(cls, *, law: str, relation: Optional[str], direction: str,
                   subject: DeclIdentity, restrictions: tuple = (),
                   substitution_signature: Any = None) -> "LawFingerprint":
        return cls(law=law, relation=relation, direction=direction,
                   subject=subject, restrictions=restrictions,
                   substitution_signature=substitution_signature)

    law = _prop("_structural", lambda st: st.law)
    relation = _prop("_structural", lambda st: st.relation)
    direction = _prop("_structural", lambda st: st.direction)
    restrictions = _prop("_structural", lambda st: st.restrictions)
    substitution_signature = _prop(
        "_structural", lambda st: st.substitution_signature)
    subject = _prop("_subject")

    def structural_signature(self) -> StructuralLawSignature:
        """Shared immutable structural signature (candidate discovery)."""
        return self._structural

    def preimage(self) -> dict:
        payload = self._structural.preimage()
        payload["subject_identity_key"] = self._subject.identity_key()
        return payload

    def _exact_key(self) -> tuple:
        return (self._structural._exact_key(),
                self._subject.identity_key())

    def fingerprint(self) -> str:
        """Digest index; equality is exact preimage equality, below."""
        payload = self._structural.preimage()
        return _digest_canonical("law-fp/v2", _canon_dict({
            **{key: canonicalize(value) for key, value in payload.items()
               if key not in ("restrictions", "substitution_signature")},
            "restrictions": ["list", [_unfreeze(r) for r in
                                      self._structural._restrictions]],
            "substitution_signature": _unfreeze(
                self._structural._substitution),
            "subject_identity_key": canonicalize(
                self._subject.identity_key()),
        }))

    def same_declaration(self, other: "LawFingerprint") -> bool:
        if not isinstance(other, LawFingerprint):
            raise RefusalError("invalid-fingerprint",
                               "same_declaration needs a LawFingerprint")
        return self._subject.identity_key() == other._subject.identity_key()

    def match_status(self, other: "LawFingerprint") -> str:
        return law_candidate_match(self, other)

    def __eq__(self, other: Any) -> bool:
        if type(other) is not LawFingerprint:
            return NotImplemented
        return self._exact_key() == other._exact_key()

    def __hash__(self) -> int:
        return hash(self._exact_key())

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
