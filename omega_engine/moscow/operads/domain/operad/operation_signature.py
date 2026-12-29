from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence
from .colours import Colour, ColourSignature
from .errors import ArityMismatchError
from .operation_id import OperationId
from .operad_domain_error import OperadDomainError
from .invalid_operation_declaration_error import InvalidOperationDeclarationError
from omega_engine_operations.domain.rop.result import Err, Ok, Result


@dataclass(frozen=True)
class OperationSignature:
    """Complete structural signature of an operadic operation."""

    op_id: OperationId
    signature: ColourSignature
    equivariant: bool = False
    residual_effect: str = "unknown"

    @property
    def arity(self) -> int:
        return self.signature.arity

    @property
    def source(self) -> tuple[Colour, ...]:
        return self.signature.source

    @property
    def source_colours(self) -> tuple[str, ...]:
        return tuple((c.name for c in self.signature.source))

    @property
    def target(self) -> Colour:
        return self.signature.target

    @property
    def target_colour(self) -> str:
        return self.signature.target.name

    @classmethod
    def unit(cls, colour: Colour | str) -> OperationSignature:
        from .operation_id import OperationId

        c = colour if isinstance(colour, Colour) else Colour(str(colour))
        return cls(
            op_id=OperationId.unit_for(c),
            signature=ColourSignature(source=[c], target=c),
            equivariant=True,
            residual_effect="identity",
        )

    @property
    def is_unit(self):
        from .operation_id import OperationId

        return (
            self.residual_effect == "identity"
            and self.arity == 1
            and (self.source[0] == self.target)
            and (self.op_id == OperationId.unit_for(self.target))
        )

    @classmethod
    def _create(
        cls, op_id, source, target, arity=None, equivariant=False, residual_effect="unknown"
    ):
        from .operation_id import OperationId

        if arity is not None and arity != len(source):
            raise ArityMismatchError("declared arity differs from ordered sources")
        return cls(
            OperationId(op_id), ColourSignature(source, target), equivariant, residual_effect
        )

    def to_dict(self):
        return {
            "skill_id": self.op_id.value,
            "arity": self.arity,
            "source_colours": list(self.source_colours),
            "target_colour": self.target_colour,
            "equivariant": self.equivariant,
            "residual_effect": self.residual_effect,
        }

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.op_id == other.op_id
            and self.signature == other.signature
            and (self.equivariant == other.equivariant)
            and (self.residual_effect == other.residual_effect)
        )

    def __hash__(self) -> int:
        return hash(
            (type(self), self.op_id, self.signature, self.equivariant, self.residual_effect)
        )

    @classmethod
    def create(
        cls,
        op_id: str,
        source: Sequence[Colour | str],
        target: Colour | str,
        arity: int | None = None,
        equivariant: bool = False,
        residual_effect: str = "unknown",
    ) -> Result[OperationSignature, OperadDomainError]:
        if (
            type(op_id) is not str
            or not op_id.strip()
            or type(source) not in (tuple, list)
            or any(type(value) not in (str, Colour) for value in source)
            or type(target) not in (str, Colour)
            or type(equivariant) is not bool
            or type(residual_effect) is not str
            or not residual_effect
            or (arity is not None and type(arity) is not int)
        ):
            return Err(InvalidOperationDeclarationError("Invalid operation declaration fields"))
        try:
            return Ok(cls._create(op_id, source, target, arity, equivariant, residual_effect))
        except OperadDomainError as error:
            return Err(error)
        except ValueError as error:
            return Err(InvalidOperationDeclarationError(str(error)))
