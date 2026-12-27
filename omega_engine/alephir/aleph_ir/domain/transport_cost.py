"""Declared transport costs (domain). Layer: domain. Owns CostVector/CostAccount and exact declared-ratio arithmetic. Declared costs are not measured costs and authorize nothing.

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


from .transport_canonical import MAX_CANONICAL_INT_BITS, RefusalError, _InvalidSnapshot, _check_denominator, _check_str, _int_too_large, _is_exact_nonneg_int
from .transport_record import TransportRecord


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

    def collection_sum_for_ratio(self) -> int:
        """Sum of all five coordinates, for the declared ratio only."""
        return sum(self.as_tuple())


@dataclass(frozen=True)
class CostAccount:
    """Declared cost account: status always ``declared-not-measured``
    (enforced), presentation/denominator part of the declared
    presentation, ``shape_complete`` reports record shape only and
    verifies no cost.  Hand-built accounts are shape claims."""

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
                         generator_cost: Optional[int] = None,
                         substitution_cost: Optional[int] = None) -> CostVector:
    """Declared cost vector of a transport record.

    Available regardless of shape completeness (declared costs of an
    incomplete record are still its declared costs; completeness is
    reported separately, e.g. via :func:`cost_account`).  Invalid cost
    fields refuse.  Nothing here measures or verifies cost.
    """
    if not isinstance(transport, TransportRecord):
        raise RefusalError("invalid-transport", "needs a TransportRecord")
    for name, value in (("generator_cost", generator_cost),
                        ("substitution_cost", substitution_cost)):
        if value is None:
            raise RefusalError(f"undeclared-cost:{name}",
                               "declare it explicitly; zero is a claim")
    for stored in (transport._adapter_cost, transport._residual_cost,
                   transport._certificate_cost):
        if isinstance(stored, _InvalidSnapshot) \
                and stored.code == "value-too-large":
            raise RefusalError(
                "value-too-large",
                f"cost magnitude bound is {MAX_CANONICAL_INT_BITS} bits")
    for name in ("adapter_cost", "residual_cost", "certificate_cost"):
        if getattr(transport, name) is None:
            raise RefusalError(f"undeclared-cost:{name}",
                               "declare it explicitly; zero is a claim")
    return CostVector(adapter=transport.adapter_cost,
                      residual=transport.residual_cost,
                      certificate=transport.certificate_cost,
                      generator=generator_cost,
                      substitution=substitution_cost)


def cost_account(transport: TransportRecord, *, generator_cost: Optional[int] = None,
                 substitution_cost: Optional[int] = None,
                 presentation: str = "caller-declared",
                 denominator: Optional[int] = None) -> CostAccount:
    vector = declared_cost_vector(transport, generator_cost=generator_cost,
                                  substitution_cost=substitution_cost)
    return CostAccount(vector=vector, presentation=presentation,
                       shape_complete=transport.shape_complete,
                       denominator=denominator)


def declared_collection_ratio(transport: TransportRecord, denominator: int, *,
                              generator_cost: Optional[int] = None,
                              substitution_cost: Optional[int] = None) -> Fraction:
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


def declared_ratio_exact(transport: TransportRecord, denominator: int, *,
                         generator_cost: int = 0,
                         substitution_cost: int = 0) -> list[int]:
    """``[numerator, denominator]`` of the declared ratio, reduced."""
    ratio = declared_collection_ratio(
        transport, denominator, generator_cost=generator_cost,
        substitution_cost=substitution_cost)
    return [ratio.numerator, ratio.denominator]
