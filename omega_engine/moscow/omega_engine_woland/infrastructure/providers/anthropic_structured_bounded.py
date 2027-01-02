"""Schema-bound text generation retains the existing full-context liability bound."""
from dataclasses import replace
import json
from omega_engine.moscow.operads.contracts.workflow_comparison_v4 import batch_response_format
from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json
from omega_engine_woland.domain.providers.types import ProviderError, thaw_json
from omega_engine_woland.domain.providers.attempt import TransportFailure, RetryClass
from .anthropic_bounded import BoundedAnthropicTransport
from .anthropic_messages import build_anthropic_body


class StructuredBoundedAnthropicTransport(BoundedAnthropicTransport):
    def _body(self, provider, model, request, output_tokens):
        dec = request.decoding
        expected = batch_response_format(loads_strict_json(request.user))
        if dec is None or thaw_json(dec.response_format) != expected:
            raise ProviderError("ANTHROPIC_BATCH_SCHEMA_MISMATCH")
        plain = replace(request, decoding=replace(dec, response_format=None))
        body = super()._body(provider, model, plain, output_tokens)
        body["output_config"] = build_anthropic_body(request, model=model, max_tokens=output_tokens)["output_config"]
        return body

    def dispatch(self, admitted):
        raw = super().dispatch(admitted)
        if json.loads(raw).get("stop_reason") != "end_turn":
            raise TransportFailure("ANTHROPIC_STRUCTURED_OUTPUT_INCOMPLETE", retry=RetryClass.TERMINAL,
                                   reply_bytes=raw, http_status=200)
        return raw
