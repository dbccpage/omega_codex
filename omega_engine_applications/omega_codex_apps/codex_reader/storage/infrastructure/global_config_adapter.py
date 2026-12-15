"""Vercel Global Config (formerly Edge Config) adapter with local JSON fallback."""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any

from ..domain.models import FeatureFlag, StorageError, StorageErrorCode
from ..domain.result import Err, Ok, Result


class GlobalConfigAdapter:
    """Reads `GLOBAL_CONFIG` / `EDGE_CONFIG` JSON or a local fallback flags file."""

    def __init__(
        self,
        local_config_path: Path | None = None,
        defaults: dict[str, object] | None = None,
    ) -> None:
        self._local_path = Path(local_config_path) if local_config_path else None
        self._defaults = dict(
            defaults
            or {
                "dag_v2_enabled": True,
                "require_100pct_edge_terms_approval": True,
                "max_packet_token_budget": 4000,
                "max_inline_blob_bytes": 262_144,
            }
        )

    def _load_source(self) -> tuple[dict[str, Any], str]:
        raw_env = (os.environ.get("GLOBAL_CONFIG") or os.environ.get("EDGE_CONFIG") or "").strip()
        if raw_env.startswith("{"):
            parsed = json.loads(raw_env)
            if isinstance(parsed, dict):
                return {**self._defaults, **parsed}, "vercel_global_config_env"
        if self._local_path and self._local_path.is_file():
            parsed = json.loads(self._local_path.read_text(encoding="utf-8"))
            if isinstance(parsed, dict):
                return {**self._defaults, **parsed}, "local_json_fallback"
        return dict(self._defaults), "defaults"

    def get_flag(self, key: str, default: object = None) -> Result[FeatureFlag, StorageError]:
        try:
            data, source = self._load_source()
        except (OSError, json.JSONDecodeError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"GlobalConfig load failed: {exc}"))
        return Ok(FeatureFlag(key=key, value=data.get(key, default), source=source))

    def get_all_flags(self) -> Result[dict[str, object], StorageError]:
        try:
            data, _ = self._load_source()
        except (OSError, json.JSONDecodeError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"GlobalConfig load failed: {exc}"))
        return Ok(data)
