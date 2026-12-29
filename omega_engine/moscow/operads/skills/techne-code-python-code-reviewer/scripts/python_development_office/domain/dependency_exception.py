from __future__ import annotations

from dataclasses import dataclass, field


@dataclass(frozen=True)
class DependencyException:
    """Exact, reviewable architecture debt; never a layer-wide allowance."""

    consumer: str
    provider: str
    rationale: str
    owner: str

    def __post_init__(self) -> None:
        for field_name in ("consumer", "provider", "rationale", "owner"):
            value = getattr(self, field_name)
            if not isinstance(value, str) or not value.strip():
                raise ValueError(f"DependencyException.{field_name} must be a non-empty string")
