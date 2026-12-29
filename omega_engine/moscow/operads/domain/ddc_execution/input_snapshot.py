"""Immutable bytes consumed by an evaluator, with their original input label."""

from dataclasses import dataclass
import hashlib


@dataclass(frozen=True)
class InputSnapshot:
    label: str
    content: bytes

    @property
    def digest(self) -> str:
        return "sha256:" + hashlib.sha256(self.content).hexdigest()

    def to_dict(self) -> dict:
        return {"label": self.label, "digest": self.digest, "byte_length": len(self.content)}
