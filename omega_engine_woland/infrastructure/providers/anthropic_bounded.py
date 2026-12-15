"""Fixed-tariff text-only Anthropic calls with full-context reservations.

No prompt estimate authorizes spending. The bound depends on Anthropic's
published standard tariff and enforced context/max_tokens contract. There is
no claim of a provider-side dollar cap. No thinking, cache writes, tools, beta
features, service-tier premiums, media, or automatic retries are enabled.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json

from omega_engine_woland.domain.providers.types import Provider, ProviderError
from omega_engine_woland.domain.providers.attempt import TransportFailure, RetryClass
from omega_engine_woland.domain.providers.budget import PriceTable, pricing_observation
from omega_engine_woland.use_cases.providers.completion import request_digest
from .anthropic_messages import AnthropicTransport, build_anthropic_body
from .http import get_bytes, post_json

MODEL = "claude-haiku-4-5-20251001"
MODEL_URL = "https://api.anthropic.com/v1/models/" + MODEL
CONTEXT_TOKENS = 200000
MODEL_OUTPUT_TOKENS = 64000
PILOT_OUTPUT_TOKENS = 4096
# Verified from the official model page before the authorized pilot. A future
# run must reverify the tariff rather than silently treating it as permanent.
TARIFF = {
    "schema_version": "woland.anthropic-tariff.v1", "model": MODEL,
    "source_url": "https://platform.claude.com/docs/en/models/haiku-4-5/overview",
    "verified_on": "2026-10-23", "valid_until_utc": "2026-10-24T00:00:00+00:00",
    "verified_at_utc": "2026-10-23T15:08:11+00:00",
    "input_microusd_per_token": 1, "output_microusd_per_token": 5,
    "billing_class": "Standard direct API, uncached text, no optional billable features",
}


def prices():
    return PriceTable({MODEL: [pricing_observation(MODEL, 1000000, 5000000,
        source=json.dumps(TARIFF, sort_keys=True), effective_from_utc="2026-10-23T00:00:00.000000Z",
        observed_at_utc="2026-10-23T15:08:11.000000Z", stale_after_utc="2026-10-24T00:00:00.000000Z")]})


def get_model(headers):
    try:
        raw = get_bytes(MODEL_URL, headers, 30, 65536)
        if len(raw) > 65536:
            raise ValueError("oversized metadata")
        return json.loads(raw)
    except Exception:
        raise ProviderError("ANTHROPIC_MODEL_METADATA_UNAVAILABLE") from None


def usage_cost(raw, output_limit):
    data = json.loads(raw)
    usage = data["usage"]
    if data.get("model") != MODEL or not data.get("id"):
        raise ProviderError("ANTHROPIC_USAGE_IDENTITY_INVALID")
    counts = [usage.get("input_tokens"), usage.get("output_tokens")]
    if (any(type(n) is not int or n < 0 for n in counts) or counts[0] > CONTEXT_TOKENS or
            counts[1] > output_limit or any(usage.get(k, 0) != 0 for k in
                ("cache_creation_input_tokens", "cache_read_input_tokens"))):
        raise ProviderError("ANTHROPIC_USAGE_OUTSIDE_BOUND")
    return {"generation_id": data["id"], "input_tokens": counts[0], "output_tokens": counts[1],
        "cost_microusd": counts[0] + counts[1]*5, "basis": "Provider token usage times pinned standard tariff",
        "status": "USAGE_PRICED_NOT_INVOICE_SETTLED", "tariff": dict(TARIFF)}


class BoundedAnthropicTransport(AnthropicTransport):
    def __init__(self, *, api_key, fetch=get_model, clock=lambda: datetime.now(timezone.utc)):
        super().__init__(api_key=api_key, timeout=120)
        self._fetch, self._clock = fetch, clock
        self._prepared, self.evidence, self._used = {}, {}, set()

    def _body(self, provider, model, request, output_tokens):
        dec = request.decoding
        if (provider != Provider.ANTHROPIC or model != MODEL or type(output_tokens) is not int or
                not 1 <= output_tokens <= PILOT_OUTPUT_TOKENS or dec is None or dec.allow_fallbacks or
                any(getattr(dec, k) is not None for k in ("seed", "logit_bias", "grammar", "thinking", "effort", "response_format")) or
                [m.role for m in request.conversation()] != ["system", "user"]):
            raise ProviderError("ANTHROPIC_HARD_BOUND_UNSUPPORTED")
        body = build_anthropic_body(request, model=model, max_tokens=output_tokens)
        body["thinking"] = {"type": "disabled"}
        body["service_tier"] = "standard_only"
        return body

    def maximum_liability(self, provider, model, request, max_output_tokens, quote):
        if self._clock() >= datetime.fromisoformat(TARIFF["valid_until_utc"]):
            raise ProviderError("ANTHROPIC_TARIFF_REVERIFICATION_REQUIRED")
        body = self._body(provider, model, request, max_output_tokens)
        metadata = self._fetch(self._headers)
        if (metadata.get("id") != MODEL or metadata.get("lifecycle") != "active" or
                type(metadata.get("max_input_tokens")) is not int or not 1 <= metadata["max_input_tokens"] <= CONTEXT_TOKENS or
                metadata.get("max_tokens") != MODEL_OUTPUT_TOKENS):
            raise ProviderError("ANTHROPIC_MODEL_BOUND_CHANGED")
        liability = CONTEXT_TOKENS + max_output_tokens*5
        self._prepared[(request_digest(request), max_output_tokens)] = (body, metadata, liability)
        return liability

    def dispatch(self, admitted):
        key = (request_digest(admitted.request), admitted.max_output_tokens)
        prepared = self._prepared.pop(key, None)
        if (prepared is None or admitted.attempt_id in self._used or not admitted.reservation_id or
                admitted.request_digest != key[0] or admitted.receipt is None or
                admitted.receipt.cost_microusd != prepared[2] or
                self._body(admitted.provider, admitted.model, admitted.request, admitted.max_output_tokens) != prepared[0]):
            raise ProviderError("ANTHROPIC_ADMISSION_MISMATCH")
        if self._clock() >= datetime.fromisoformat(TARIFF["valid_until_utc"]):
            raise ProviderError("ANTHROPIC_TARIFF_REVERIFICATION_REQUIRED")
        self._used.add(admitted.attempt_id)
        body, metadata, liability = prepared
        self.evidence[admitted.attempt_id] = {"schema_version": "woland.anthropic-liability.v1",
            "model_url": MODEL_URL, "model_snapshot": metadata, "wire_body": body, "tariff": dict(TARIFF),
            "input_token_bound": CONTEXT_TOKENS, "output_token_bound": admitted.max_output_tokens,
            "maximum_liability_microusd": liability, "provider_dollar_cap": False,
            "basis": "Full context plus max_tokens at pinned published standard tariff; no optional billable features"}
        raw = post_json(self._url, self._headers, body, self.timeout)
        try:
            observed = usage_cost(raw, admitted.max_output_tokens)
        except Exception:
            raise TransportFailure("ANTHROPIC_USAGE_OUTSIDE_BOUND", retry=RetryClass.TERMINAL,
                                   reply_bytes=raw, http_status=200) from None
        self.evidence[admitted.attempt_id]["usage_cost_observation"] = observed
        return raw
