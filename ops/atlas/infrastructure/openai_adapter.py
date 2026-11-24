"""Urllib OpenAI Vector Store HTTP adapter implementing OpenAIVectorStorePort."""

from __future__ import annotations

import json
from typing import Any
import urllib.error
import urllib.request


class UrllibOpenAIVectorStoreAdapter:
    """Direct HTTP client for OpenAI Vector Store metadata and search."""

    def fetch_store_metadata(self, api_key: str, store_ids: list[str]) -> list[dict[str, Any]]:
        stores_out: list[dict[str, Any]] = []
        for sid in store_ids:
            req = urllib.request.Request(
                f"https://api.openai.com/v1/vector_stores/{sid}",
                headers={"Authorization": f"Bearer {api_key}", "OpenAI-Beta": "assistants=v2"},
            )
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                    stores_out.append(
                        {
                            "id": data.get("id", sid),
                            "name": data.get("name"),
                            "status": data.get("status"),
                            "usage_bytes": data.get("usage_bytes"),
                            "file_counts": data.get("file_counts"),
                            "expires_after": data.get("expires_after"),
                        }
                    )
            except urllib.error.URLError as e:
                stores_out.append({"id": sid, "error": str(e)})
        return stores_out

    def search_stores(
        self, api_key: str, query: str, store_ids: list[str], max_num_results: int
    ) -> list[dict[str, Any]]:
        results_by_store: list[dict[str, Any]] = []
        for sid in store_ids:
            payload = json.dumps(
                {"query": query, "max_num_results": max_num_results, "rewrite_query": False}
            ).encode("utf-8")
            req = urllib.request.Request(
                f"https://api.openai.com/v1/vector_stores/{sid}/search",
                data=payload,
                method="POST",
                headers={
                    "Authorization": f"Bearer {api_key}",
                    "Content-Type": "application/json",
                    "OpenAI-Beta": "assistants=v2",
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=20) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                    results_by_store.append({"vector_store_id": sid, "hits": data.get("data", [])})
            except urllib.error.URLError as e:
                results_by_store.append({"vector_store_id": sid, "error": str(e)})
        return results_by_store
