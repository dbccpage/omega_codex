"""Filesystem composition for the pure model registry."""

import json
from pathlib import Path

from omega_engine_woland.domain.providers.model_registry import ModelRegistry


def load_model_registry(path: Path) -> ModelRegistry:
    with path.open(encoding="utf-8") as source:
        return ModelRegistry.from_dict(json.load(source))
