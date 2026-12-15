"""Upstash Redis REST adapter for caching and sliding-window rate limiting with thread-safe local fallback."""

from __future__ import annotations

import json
import os
import threading
import time
from typing import Any
from urllib import error, request

from ..domain.models import RateLimitResult, StorageError, StorageErrorCode
from ..domain.result import Err, Ok, Result


class UpstashRedisAdapter:
    """Uses Upstash Redis REST (`UPSTASH_REDIS_REST_URL`/`TOKEN`); falls back cleanly to in-memory TTL store."""

    def __init__(
        self,
        rest_url: str | None = None,
        rest_token: str | None = None,
        opener: Any = None,
    ) -> None:
        self._url = (rest_url if rest_url is not None else os.environ.get("UPSTASH_REDIS_REST_URL", "")).strip().rstrip("/")
        self._token = (
            rest_token if rest_token is not None else os.environ.get("UPSTASH_REDIS_REST_TOKEN", "")
        ).strip()
        self._opener = opener
        self._lock = threading.Lock()
        self._cache: dict[str, tuple[str, float | None]] = {}
        self._windows: dict[str, list[float]] = {}

    @property
    def is_remote(self) -> bool:
        return bool(self._url and self._token)

    def _pipeline(self, commands: list[list[Any]]) -> Result[list[Any], StorageError]:
        body = json.dumps(commands).encode("utf-8")
        req = request.Request(
            f"{self._url}/pipeline",
            data=body,
            method="POST",
            headers={
                "Authorization": f"Bearer {self._token}",
                "Content-Type": "application/json",
            },
        )
        try:
            open_fn = self._opener or request.urlopen
            with open_fn(req, timeout=10) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
            if not isinstance(payload, list):
                return Err(StorageError(StorageErrorCode.BACKEND_ERROR, "Unexpected Upstash pipeline response"))
            return Ok([entry.get("result") for entry in payload])
        except (error.URLError, OSError, json.JSONDecodeError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Upstash Redis pipeline failed: {exc}"))

    def get_cached(self, key: str) -> Result[str | None, StorageError]:
        if self.is_remote:
            res = self._pipeline([["GET", key]])
            if res.is_err():
                return Err(res.error)
            val = res.value[0]
            return Ok(str(val) if val is not None else None)

        now = time.monotonic()
        with self._lock:
            entry = self._cache.get(key)
            if entry is None:
                return Ok(None)
            val, expires = entry
            if expires is not None and now >= expires:
                self._cache.pop(key, None)
                return Ok(None)
            return Ok(val)

    def set_cached(self, key: str, value: str, ttl_seconds: int = 300) -> Result[None, StorageError]:
        if self.is_remote:
            res = self._pipeline([["SET", key, value, "EX", int(ttl_seconds)]])
            if res.is_err():
                return Err(res.error)
            return Ok(None)

        expires = time.monotonic() + max(1, ttl_seconds)
        with self._lock:
            self._cache[key] = (value, expires)
        return Ok(None)

    def check_rate_limit(
        self, subject_key: str, limit: int = 60, window_seconds: int = 60
    ) -> Result[RateLimitResult, StorageError]:
        now_epoch = int(time.time())
        if self.is_remote:
            rkey = f"rl:{subject_key}:{now_epoch // max(1, window_seconds)}"
            res = self._pipeline([["INCR", rkey], ["EXPIRE", rkey, int(window_seconds)]])
            if res.is_err():
                return Err(res.error)
            count = int(res.value[0] or 1)
            allowed = count <= limit
            return Ok(
                RateLimitResult(
                    allowed=allowed,
                    remaining=max(0, limit - count),
                    limit=limit,
                    reset_epoch_s=((now_epoch // window_seconds) + 1) * window_seconds,
                    backend="upstash_redis",
                )
            )

        now = time.monotonic()
        cutoff = now - window_seconds
        with self._lock:
            timestamps = [t for t in self._windows.get(subject_key, []) if t > cutoff]
            allowed = len(timestamps) < limit
            if allowed:
                timestamps.append(now)
            self._windows[subject_key] = timestamps
            remaining = max(0, limit - len(timestamps))
        return Ok(
            RateLimitResult(
                allowed=allowed,
                remaining=remaining,
                limit=limit,
                reset_epoch_s=now_epoch + window_seconds,
                backend="in_memory_fallback",
            )
        )
