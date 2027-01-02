"""Text-only OpenRouter liability contract; reserve before sending, never retry.

The vendor enforces price routing and context/output limits. Reserve the entire
context (not an estimated prompt) plus the output cap at those maximum prices.
No tools, media, plugins, reasoning, BYOK routing, or per-request fees are enabled.
This is a narrow supported deployment, not a general provider-price estimator.
"""
from __future__ import annotations

import json
from decimal import Decimal
from urllib.parse import urlencode

from omega_engine_woland.domain.providers.types import Provider, ProviderError
from omega_engine_woland.use_cases.providers.completion import request_digest

from .http import get_bytes, post_json
from .openai_compat import (
    OPENROUTER_BASE_URL,
    OpenAiCompatTransport,
    build_openai_compat_body,
    build_openai_compat_headers,
)

MODEL = "openai/gpt-4o-mini"
ENDPOINT_URL = f"{OPENROUTER_BASE_URL}/models/{MODEL}/endpoints"
CONTEXT_TOKENS = 128000
OUTPUT_TOKENS = 16384
# USD/million tokens: conservative server-enforced ceilings, not list prices.
PRICE_CAP = {"prompt": 1, "completion": 2, "request": 0, "image": 0}


def get_json(url, headers=None):
    try:
        raw = get_bytes(url, headers or {}, 30, 2_000_000)
        if len(raw) > 2_000_000:
            raise ValueError("response too large")
        return json.loads(raw)
    except Exception:
        # URL/header exception representations must never disclose credentials.
        raise ProviderError("BOUNDED_PROVIDER_METADATA_UNAVAILABLE") from None


class BoundedOpenRouterTransport(OpenAiCompatTransport):
    def __init__(self, *, api_key, max_tokens, fetch=get_json):
        super().__init__(Provider.OPENROUTER, api_key=api_key, max_tokens=max_tokens, timeout=120)
        self._fetch = fetch
        self._prepared = {}
        self._used = set()
        self.evidence = {}

    def __call__(self, *args, **kwargs):
        raise ProviderError("BUDGETED_ADMISSION_REQUIRED")

    def _body(self, provider, model, request, output_tokens):
        if (provider != Provider.OPENROUTER or model != MODEL or
                type(output_tokens) is not int or not 1 <= output_tokens <= OUTPUT_TOKENS or
                request.decoding is None or request.decoding.allow_fallbacks or
                not request.decoding.require_parameters or request.decoding.thinking is not None or
                request.decoding.effort is not None or request.decoding.grammar is not None):
            raise ProviderError("HARD_BUDGET_DEPLOYMENT_UNSUPPORTED")
        messages = request.conversation()
        if len(messages) != 2 or [m.role for m in messages] != ["system", "user"]:
            raise ProviderError("HARD_BUDGET_TEXT_INTERFACE_REQUIRED")
        body = build_openai_compat_body(request, model=model, max_tokens=output_tokens, provider=provider)
        body["provider"].update(only=["openai"], order=["openai"], max_price=dict(PRICE_CAP))
        body.update(usage={"include": True}, plugins=[], transforms=[])
        return body

    def maximum_liability(self, provider, model, request, max_output_tokens, quote):
        body = self._body(provider, model, request, max_output_tokens)
        snapshot = self._fetch(ENDPOINT_URL)
        data = snapshot.get("data", {})
        matches = [e for e in data.get("endpoints", []) if e.get("tag") == "openai"]
        if data.get("id") != MODEL or len(matches) != 1:
            raise ProviderError("HARD_BUDGET_ENDPOINT_UNAVAILABLE")
        endpoint = matches[0]
        context, output = endpoint.get("context_length"), endpoint.get("max_completion_tokens")
        if (type(context) is not int or not 1 <= context <= CONTEXT_TOKENS or
                type(output) is not int or not max_output_tokens <= output <= OUTPUT_TOKENS or
                not {"max_tokens", "response_format"} <= set(endpoint.get("supported_parameters", []))):
            raise ProviderError("HARD_BUDGET_TOKEN_CONTRACT_CHANGED")
        prices = endpoint.get("pricing", {})
        for name, value in prices.items():
            amount = Decimal(str(value))
            if not amount.is_finite() or amount < 0:
                raise ProviderError("HARD_BUDGET_PRICING_INVALID")
            if name in ("prompt", "completion", "input_cache_read"):
                cap = PRICE_CAP["prompt" if name == "input_cache_read" else name]
                if amount * 1_000_000 > cap:
                    raise ProviderError("HARD_BUDGET_PRICE_CAP_EXCEEDED")
            elif amount != 0:
                raise ProviderError("HARD_BUDGET_EXTRA_FEE_UNSUPPORTED")
        if not {"prompt", "completion"} <= prices.keys():
            raise ProviderError("HARD_BUDGET_PRICING_INVALID")
        liability = CONTEXT_TOKENS * PRICE_CAP["prompt"] + max_output_tokens * PRICE_CAP["completion"]
        self._prepared[(request_digest(request), max_output_tokens)] = (body, snapshot, liability)
        return liability

    def dispatch(self, admitted):
        key = (request_digest(admitted.request), admitted.max_output_tokens)
        prepared = self._prepared.pop(key, None)
        if (prepared is None or admitted.attempt_id in self._used or not admitted.reservation_id or
                admitted.request_digest != key[0] or admitted.receipt is None or
                admitted.receipt.cost_microusd != prepared[2] or
                self._body(admitted.provider, admitted.model, admitted.request, admitted.max_output_tokens) != prepared[0]):
            raise ProviderError("HARD_BUDGET_ADMISSION_MISMATCH")
        self._used.add(admitted.attempt_id)
        body, snapshot, liability = prepared
        self.evidence[admitted.attempt_id] = {"schema_version": "woland.openrouter-liability.v1",
            "endpoint_url": ENDPOINT_URL, "endpoint_snapshot": snapshot, "wire_body": body,
            "maximum_liability_microusd": liability, "input_token_bound": CONTEXT_TOKENS,
            "output_token_bound": admitted.max_output_tokens, "price_cap": dict(PRICE_CAP),
            "basis": "Full context plus output ceiling at server-enforced maximum token prices"}
        return post_json(self._url, build_openai_compat_headers(api_key=self._key, provider=self.provider), body, self.timeout)

    def generation_receipt(self, generation_id):
        return self._fetch(f"{OPENROUTER_BASE_URL}/generation?" + urlencode({"id": generation_id}),
            build_openai_compat_headers(api_key=self._key, provider=self.provider))
