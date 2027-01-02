"""Content-Addressed Prompt-Shape Shelf for O(1) fast-path dispatch.

AuthorityEffect: None.
Governing standard: Milestone 2 Feature 9.
Maps ShapeSignature -> (NormalizedMatcher, OperadPipeline, HostVerifierSet, UncertifiedObligations).
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence, Tuple

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.domain.value_objects.base import ValueObject


@dataclass(frozen=True)
class ShapeSignature(ValueObject):
    """Content-addressed shape signature identifying contract, regime, and schema."""

    contract_id: str
    regime_id: str
    schema_digest: str

    def __post_init__(self) -> None:
        if not isinstance(self.contract_id, str) or not self.contract_id.strip():
            raise ValueError("contract_id must be a non-empty string")
        if not isinstance(self.regime_id, str) or not self.regime_id.strip():
            raise ValueError("regime_id must be a non-empty string")
        if not isinstance(self.schema_digest, str) or not self.schema_digest.strip():
            raise ValueError("schema_digest must be a non-empty string")

    @property
    def shape_digest(self) -> str:
        raw = f"{self.contract_id}:{self.regime_id}:{self.schema_digest}".encode("utf-8")
        return f"sha256:{hashlib.sha256(raw).hexdigest()}"


@dataclass(frozen=True)
class ShelfEntry(ValueObject):
    """Registered entry on the Prompt-Shape Shelf."""

    normalizer_id: str
    verifier_set_id: str
    uncertified_obligations: Tuple[str, ...]
    operad_pipeline: Tuple[Any, ...] = ()
    normalizer: Any = None
    verifier_set: Any = None

    def __post_init__(self) -> None:
        if not isinstance(self.normalizer_id, str):
            raise TypeError("normalizer_id must be a string")
        if not isinstance(self.verifier_set_id, str):
            raise TypeError("verifier_set_id must be a string")
        if not isinstance(self.uncertified_obligations, tuple):
            object.__setattr__(self, "uncertified_obligations", tuple(self.uncertified_obligations))
        if not isinstance(self.operad_pipeline, tuple):
            object.__setattr__(self, "operad_pipeline", tuple(self.operad_pipeline))


# Alias for domain consistency with request terminology
RegisteredShapeEntry = ShelfEntry


class PromptShapeShelf:
    """In-memory content-addressed prompt shape shelf providing O(1) lookup."""

    def __init__(self) -> None:
        self._registry: dict[ShapeSignature, ShelfEntry] = {}

    def register(
        self,
        signature: ShapeSignature,
        entry: ShelfEntry,
    ) -> Result[ShelfEntry, Refusal]:
        """Register a shape entry on the shelf, supporting overwrite."""
        if not isinstance(signature, ShapeSignature):
            return Err(
                Refusal(
                    code="INVALID_SHAPE_SIGNATURE",
                    message=f"Expected ShapeSignature, got {type(signature).__name__}",
                )
            )
        if not isinstance(entry, ShelfEntry):
            return Err(
                Refusal(
                    code="INVALID_SHELF_ENTRY",
                    message=f"Expected ShelfEntry, got {type(entry).__name__}",
                )
            )
        self._registry[signature] = entry
        return Ok(entry)

    def lookup(self, signature: ShapeSignature) -> Result[ShelfEntry, Refusal]:
        """Look up a pre-screened shape entry in O(1) time."""
        if not isinstance(signature, ShapeSignature):
            return Err(
                Refusal(
                    code="INVALID_SHAPE_SIGNATURE",
                    message=f"Expected ShapeSignature, got {type(signature).__name__}",
                )
            )
        entry = self._registry.get(signature)
        if entry is None:
            return Err(
                Refusal(
                    code="SHAPE_NOT_REGISTERED",
                    message=f"ShapeSignature {signature} is not registered on shelf",
                )
            )
        return Ok(entry)

    def contains(self, signature: ShapeSignature) -> bool:
        return signature in self._registry

    def __contains__(self, signature: ShapeSignature) -> bool:
        return signature in self._registry

    def __len__(self) -> int:
        return len(self._registry)

    def clear(self) -> None:
        self._registry.clear()

    def registered_signatures(self) -> Tuple[ShapeSignature, ...]:
        return tuple(self._registry.keys())

    def validate_monomial_terms(self, monomials: Sequence[Mapping[str, Any]]) -> Result[None, Refusal]:
        """Validate sparse monomial representations for exponent duplication."""
        seen = set()
        for m in monomials:
            powers = tuple(m.get("powers", ()))
            if powers in seen:
                return Err(Refusal(code="DUPLICATE_POWERS", message=f"Duplicate exponent vector: {powers}"))
            seen.add(powers)
        return Ok(None)

    def validate_sparse_terms(self, terms: Sequence[tuple[int, int, Any]]) -> Result[None, Refusal]:
        """Validate sparse matrix/tensor terms for coordinate duplication."""
        seen = set()
        for r, c, _ in terms:
            coord = (r, c)
            if coord in seen:
                return Err(Refusal(code="DUPLICATE_POWERS", message=f"Duplicate coordinate: {coord}"))
            seen.add(coord)
        return Ok(None)

    def validate_cochain_entries(self, entries: Sequence[Mapping[str, Any]]) -> Result[None, Refusal]:
        """Validate cochain entry indices for duplication."""
        seen = set()
        for e in entries:
            idx = e.get("index")
            if idx in seen:
                return Err(Refusal(code="DUPLICATE_POWERS", message=f"Duplicate cochain index: {idx}"))
            seen.add(idx)
        return Ok(None)

    def validate_coefficient_arrays(self, arrays: Sequence[Any], expected_count: int = 5) -> Result[None, Refusal]:
        """Validate coefficient array dimensionality."""
        if len(arrays) != expected_count:
            return Err(
                Refusal(
                    code="FIVE_COEFFICIENT_ARRAYS_REQUIRED",
                    message=f"Expected {expected_count} coefficient arrays, observed {len(arrays)}",
                )
            )
        return Ok(None)

    def validate_monomial_object(self, obj: Mapping[str, Any]) -> Result[None, Refusal]:
        """Validate closed monomial object keys (only 'powers' and 'coeff' admitted)."""
        allowed = {"powers", "coeff"}
        keys = set(obj.keys())
        if not allowed.issubset(keys):
            return Err(Refusal(code="CLOSED_MONOMIAL_OBJECT_REQUIRED", message=f"Missing required keys: {allowed - keys}"))
        if keys != allowed:
            return Err(Refusal(code="CLOSED_MONOMIAL_OBJECT_REQUIRED", message=f"Extra keys forbidden: {keys - allowed}"))
        return Ok(None)

    def validate_exponent_tuple(self, powers: Sequence[int], expected_len: int = 3, max_bound: int = 4) -> Result[None, Refusal]:
        """Validate exact exponent tuple length, non-negativity, and degree profile."""
        if len(powers) != expected_len:
            return Err(
                Refusal(
                    code="THREE_EXACT_EXPONENTS_0_TO_4_REQUIRED",
                    message=f"Expected {expected_len} exponents, observed {len(powers)}",
                )
            )
        for p in powers:
            if not isinstance(p, int) or isinstance(p, bool) or p < 0 or p > max_bound:
                return Err(Refusal(code="JSON_INTEGER_OUT_OF_PROFILE", message=f"Exponent {p} out of profile [0, {max_bound}]"))
        return Ok(None)

    def validate_polynomial_leading_coefficient(self, coeff: Fraction) -> Result[None, Refusal]:
        """Validate monic leading coefficient invariant (leading coefficient must equal 1)."""
        if coeff != Fraction(1, 1):
            return Err(Refusal(code="NONMONIC_LEADING_COEFFICIENT", message=f"Leading coefficient must be 1, got {coeff}"))
        return Ok(None)

    def validate_grid_polynomial(
        self,
        poly_degree: int,
        max_degree: int = 4,
        vanishing_on_grid: Sequence[int] | None = None,
        code: str = "JSON_INTEGER_OUT_OF_PROFILE",
    ) -> Result[None, Refusal]:
        """Validate polynomial degree bounds to prevent finite grid aliasing."""
        if poly_degree > max_degree:
            return Err(
                Refusal(
                    code=code,
                    message=f"Polynomial degree {poly_degree} exceeds grid bound {max_degree}",
                )
            )
        return Ok(None)


__all__ = [
    "PromptShapeShelf",
    "RegisteredShapeEntry",
    "ShapeSignature",
    "ShelfEntry",
]
