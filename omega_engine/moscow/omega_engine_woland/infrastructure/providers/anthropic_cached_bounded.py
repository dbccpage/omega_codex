"""Five-minute stable-system-prefix cache with a cold-write maximum liability.

This is a new opt-in transport; historical uncached bindings remain untouched.
No keepalive inference, cache-hit assumption, or refund authorizes spending.
"""
from datetime import datetime
import json
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.domain.providers.attempt import TransportFailure, RetryClass
from omega_engine_woland.domain.providers.budget import PriceTable, pricing_observation
from omega_engine_woland.use_cases.providers.completion import request_digest
from .anthropic_bounded import MODEL, CONTEXT_TOKENS, TARIFF
from .anthropic_structured_bounded import StructuredBoundedAnthropicTransport
from .http import post_json

CACHE_TARIFF={**TARIFF,"schema_version":"woland.anthropic-cached-tariff.v1",
    "cache_source_url":"https://platform.claude.com/docs/en/build-with-claude/prompt-caching",
    "verified_at_utc":"2026-10-23T16:08:48+00:00","cache_ttl":"5m","minimum_cache_tokens":4096,
    "input_nanousd_per_token":1000,"cache_write_nanousd_per_token":1250,
    "cache_read_nanousd_per_token":100,"output_nanousd_per_token":5000,
    "billing_class":"Standard direct API text, five-minute prompt cache, no other billable features"}


def cached_prices():
    return PriceTable({MODEL:[pricing_observation(MODEL,1250000,5000000,
        source=json.dumps(CACHE_TARIFF,sort_keys=True),effective_from_utc="2026-10-23T00:00:00.000000Z",
        observed_at_utc="2026-10-23T16:08:48.000000Z",stale_after_utc="2026-10-24T00:00:00.000000Z")]})


def cached_usage_cost(raw, output_limit):
    data=json.loads(raw)
    usage=data["usage"]
    keys=("input_tokens","cache_creation_input_tokens","cache_read_input_tokens","output_tokens")
    counts=[usage.get(k,0) if 'cache_' in k else usage.get(k) for k in keys]
    if data.get("model")!=MODEL or not data.get("id") or any(type(n) is not int or n<0 for n in counts):
        raise ProviderError("ANTHROPIC_CACHE_USAGE_INVALID")
    plain,write,read,out=counts
    creation=usage.get("cache_creation",{})
    if (type(creation) is not dict or any(k not in ("ephemeral_5m_input_tokens","ephemeral_1h_input_tokens") for k in creation)
            or any(type(n) is not int or n<0 for n in creation.values()) or
            creation.get("ephemeral_1h_input_tokens",0)!=0 or
            creation.get("ephemeral_5m_input_tokens",0)!=write or
            plain+write+read>CONTEXT_TOKENS or out>output_limit or usage.get("service_tier","standard")!="standard"):
        raise ProviderError("ANTHROPIC_CACHE_USAGE_OUTSIDE_BOUND")
    nano=plain*1000+write*1250+read*100+out*5000
    return {"generation_id":data["id"],**dict(zip(keys,counts)),"total_input_tokens":plain+write+read,
        "cost_nanousd":nano,"cost_microusd":(nano+999)//1000,"rounding":"up to whole micro-USD",
        "cache_status":"HIT" if read else ("WRITE" if write else "NOT_CACHED"),
        "status":"USAGE_PRICED_NOT_INVOICE_SETTLED","tariff":dict(CACHE_TARIFF)}


def prefix_digest(body):
    return digest_bytes(canonical_bytes({key:body[key] for key in
        ("model","system","thinking","service_tier","output_config")}))


class CachedStructuredAnthropicTransport(StructuredBoundedAnthropicTransport):
    def _body(self, provider, model, request, output_tokens):
        body=super()._body(provider,model,request,output_tokens)
        if not body["system"]:
            raise ProviderError("ANTHROPIC_CACHE_PREFIX_EMPTY")
        body["system"]=[{"type":"text","text":body["system"],"cache_control":{"type":"ephemeral","ttl":"5m"}}]
        return body

    def maximum_liability(self, provider, model, request, max_output_tokens, quote):
        super().maximum_liability(provider,model,request,max_output_tokens,quote)
        key=(request_digest(request),max_output_tokens)
        body,metadata,_=self._prepared[key]
        liability=CONTEXT_TOKENS*5//4+max_output_tokens*5
        self._prepared[key]=(body,metadata,liability)
        return liability

    def dispatch(self, admitted):
        key=(request_digest(admitted.request),admitted.max_output_tokens)
        prepared=self._prepared.pop(key,None)
        if (prepared is None or admitted.attempt_id in self._used or not admitted.reservation_id or
                admitted.request_digest!=key[0] or admitted.receipt is None or
                admitted.receipt.cost_microusd!=prepared[2] or
                self._body(admitted.provider,admitted.model,admitted.request,admitted.max_output_tokens)!=prepared[0]):
            raise ProviderError("ANTHROPIC_ADMISSION_MISMATCH")
        if self._clock()>=datetime.fromisoformat(CACHE_TARIFF["valid_until_utc"]):
            raise ProviderError("ANTHROPIC_TARIFF_REVERIFICATION_REQUIRED")
        self._used.add(admitted.attempt_id)
        body,metadata,liability=prepared
        self.evidence[admitted.attempt_id]={"schema_version":"woland.anthropic-cached-liability.v1",
            "model_snapshot":metadata,"wire_body":body,"tariff":dict(CACHE_TARIFF),
            "prefix_digest":prefix_digest(body),"input_token_bound":CONTEXT_TOKENS,
            "output_token_bound":admitted.max_output_tokens,"maximum_liability_microusd":liability,
            "provider_dollar_cap":False,"basis":"Entire input at cold five-minute cache-write rate plus output cap"}
        raw=post_json(self._url,self._headers,body,self.timeout)
        try:
            observation=cached_usage_cost(raw,admitted.max_output_tokens)
        except Exception:
            raise TransportFailure("ANTHROPIC_CACHE_USAGE_OUTSIDE_BOUND",retry=RetryClass.TERMINAL,reply_bytes=raw,http_status=200) from None
        self.evidence[admitted.attempt_id]["usage_cost_observation"]=observation
        if json.loads(raw).get("stop_reason")!="end_turn":
            raise TransportFailure("ANTHROPIC_STRUCTURED_OUTPUT_INCOMPLETE",retry=RetryClass.TERMINAL,reply_bytes=raw,http_status=200)
        return raw
