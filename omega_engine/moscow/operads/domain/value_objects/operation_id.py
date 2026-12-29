from __future__ import annotations

from dataclasses import dataclass

from ._base_id import _BaseId


@dataclass(frozen=True, slots=True)
class OperationId(_BaseId):
    @property
    def is_unit(self) -> bool:
        return self.value.startswith("id_")

    @classmethod
    def unit_for(cls, colour: object) -> OperationId:
        c_name = getattr(colour, "name", str(colour))
        return cls(f"id_{c_name}")
