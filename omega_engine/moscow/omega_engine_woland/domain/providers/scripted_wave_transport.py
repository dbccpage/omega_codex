"""Injected port for an offline scripted wave; no default transport is supplied."""

from typing import Protocol


class ScriptedWaveTransport(Protocol):
    def __call__(self, calls: tuple[tuple[int, int], ...]) -> str:
        """Return the scripted response for a batch of intervals."""
        ...
