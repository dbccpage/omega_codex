"""Opaque-box HTTP & SSE client for Omega Codex Reader / DAG v2 APIs."""

from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Any, Mapping
from urllib.parse import quote

import httpx


@dataclass(frozen=True, slots=True)
class SseEvent:
    """Single parsed Server-Sent Events frame."""

    event: str | None
    data: dict[str, Any] | str
    raw: str


class CodexApiClient:
    """Synchronous httpx wrapper covering v1 health/providers and v2 DAG/LLM endpoints."""

    def __init__(self, base_url: str, *, timeout_s: float = 15.0) -> None:
        self.base_url = base_url.rstrip("/")
        self._client = httpx.Client(base_url=self.base_url, timeout=timeout_s)

    def __enter__(self) -> CodexApiClient:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def close(self) -> None:
        self._client.close()

    @staticmethod
    def require_json(resp: httpx.Response, *, expected_status: int = 200) -> dict[str, Any]:
        """Assert expected HTTP status and return parsed JSON object."""
        if resp.status_code != expected_status:
            raise AssertionError(
                f"{resp.request.method} {resp.request.url} returned HTTP {resp.status_code} "
                f"(expected {expected_status}): {resp.text[:500]}"
            )
        try:
            data = resp.json()
        except ValueError as exc:
            raise AssertionError(
                f"{resp.request.method} {resp.request.url} returned non-JSON body: {resp.text[:500]}"
            ) from exc
        if not isinstance(data, dict):
            raise AssertionError(f"Expected JSON object from {resp.request.url}, got {type(data).__name__}")
        return data

    def health(self) -> httpx.Response:
        return self._client.get("/api/health")

    def providers(self) -> httpx.Response:
        return self._client.get("/api/providers")

    def graph_overview(self, params: Mapping[str, Any] | None = None) -> httpx.Response:
        return self._client.get("/api/v2/graph/overview", params=params)

    def get_node(self, node_id: str) -> httpx.Response:
        return self._client.get(f"/api/v2/nodes/{quote(node_id, safe='')}")

    def get_edge(self, edge_id: str) -> httpx.Response:
        return self._client.get(f"/api/v2/edges/{quote(edge_id, safe='')}")

    def get_node_chain(self, node_id: str) -> httpx.Response:
        return self._client.get(f"/api/v2/nodes/{quote(node_id, safe='')}/chain")

    def get_gaps(self, params: Mapping[str, Any] | None = None) -> httpx.Response:
        return self._client.get("/api/v2/gaps", params=params)

    def search_hybrid(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/search/hybrid", json=dict(payload))

    def build_packet(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/packets/build", json=dict(payload))

    def propose_node(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/proposals/node", json=dict(payload))

    def propose_edge(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/proposals/edge", json=dict(payload))

    def verify_proposal(self, proposal_id: str) -> httpx.Response:
        return self._client.post(f"/api/v2/proposals/{quote(proposal_id, safe='')}/verify")

    def compile_paper(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/papers/compile", json=dict(payload))

    def ingest_source(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/ingest/source", json=dict(payload))

    def claim_lease(self, payload: Mapping[str, Any]) -> httpx.Response:
        return self._client.post("/api/v2/leases/claim", json=dict(payload))

    def stream_chat(
        self,
        payload: Mapping[str, Any],
        *,
        path: str = "/api/v2/chat",
    ) -> list[SseEvent]:
        """POST to SSE chat endpoint and parse `data:` frames fail-closed."""
        events: list[SseEvent] = []
        with self._client.stream("POST", path, json=dict(payload)) as resp:
            if resp.status_code != 200:
                body = resp.read().decode("utf-8", errors="replace")
                raise AssertionError(
                    f"POST {path} returned HTTP {resp.status_code} (expected 200): {body[:500]}"
                )
            ctype = resp.headers.get("content-type", "")
            if "text/event-stream" not in ctype.lower():
                raise AssertionError(
                    f"POST {path} returned unexpected Content-Type {ctype!r} (expected text/event-stream)"
                )
            current_event: str | None = None
            data_lines: list[str] = []
            for line in resp.iter_lines():
                if line == "":
                    if data_lines:
                        raw = "\n".join(data_lines)
                        parsed: dict[str, Any] | str
                        try:
                            obj = json.loads(raw)
                            parsed = obj if isinstance(obj, dict) else raw
                        except json.JSONDecodeError:
                            parsed = raw
                        events.append(SseEvent(event=current_event, data=parsed, raw=raw))
                        current_event = None
                        data_lines.clear()
                    continue
                if line.startswith("event:"):
                    current_event = line[6:].strip()
                elif line.startswith("data:"):
                    data_lines.append(line[5:].strip())
            if data_lines:
                raw = "\n".join(data_lines)
                try:
                    obj = json.loads(raw)
                    parsed = obj if isinstance(obj, dict) else raw
                except json.JSONDecodeError:
                    parsed = raw
                events.append(SseEvent(event=current_event, data=parsed, raw=raw))
        return events
