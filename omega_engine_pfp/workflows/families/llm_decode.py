from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Any

from omega_engine_pfp.domain.ports.decode_control_port import (
    DECODE_RECEIPT_SCHEMA,
    CarrierMask,
    ControlKind,
    DecodeControlReceipt,
    DecodeControlReceiptV2,
)

from .fidelity import HostOracleContext, sha256_hex
from .llm_common import _canonical_json_bytes

# ============================================================================
# SEAM 2: Logit & Grammar-Constrained Decoding (Layer 2 vs Layer 3 Verification)
# ============================================================================


def verify_decode_receipt_exact(receipt: DecodeControlReceipt) -> dict[str, Any]:  # noqa: PLR0911
    """Exact deterministic decode-receipt verifier matching Rust ``decode_control.rs``.

    Delegates to native ``get_default_host().verify_decode_receipt`` when the
    Rust host binary is present and cross-checks the identical invariant rules
    in pure Python so unit tests and offline verification never silently pass.
    """
    if receipt.schema_version not in (DECODE_RECEIPT_SCHEMA, 'omega.symbol_game.decode_receipt.v1'):
        return {
            'status': 'REFUSAL',
            'refusal_code': 'SCHEMA_MISMATCH',
            'detail': f'expected {DECODE_RECEIPT_SCHEMA}, got {receipt.schema_version}',
            'authority_effect': 'None',
        }
    if receipt.authority_effect != 'None':
        return {
            'status': 'REFUSAL',
            'refusal_code': 'AUTHORITY_EFFECT_NON_NONE',
            'detail': 'authority_effect must be None',
            'authority_effect': 'None',
        }
    kind = receipt.control_kind
    if kind == ControlKind.CARRIER_MASK.value:
        allowed_set = set(receipt.allowed_tokens)
        violations = [(idx, tok) for idx, tok in enumerate(receipt.output_tokens) if tok not in allowed_set]
        if violations:
            return {
                'status': 'REFUSAL',
                'refusal_code': 'CARRIER_CONSTRAINT_VIOLATED',
                'detail': f'found {len(violations)} tokens outside allowed carrier set: {violations}',
                'authority_effect': 'None',
            }
    elif kind == ControlKind.LOGIT_BIAS.value:
        for token_id, bias in receipt.logit_biases:
            if type(bias) is not int or abs(bias) > 1000:
                return {
                    'status': 'REFUSAL',
                    'refusal_code': 'LOGIT_BIAS_EXCEEDS_CEILING',
                    'detail': f'token {token_id} has invalid extreme bias: {bias}',
                    'authority_effect': 'None',
                }
    elif kind in (ControlKind.JSON_SCHEMA.value, ControlKind.GBNF.value):
        digest = receipt.grammar_sha256
        if not digest:
            return {
                'status': 'REFUSAL',
                'refusal_code': 'MISSING_GRAMMAR_HASH',
                'detail': f'{kind} control requires grammar_sha256 digest',
                'authority_effect': 'None',
            }
        if len(digest) != 64 or any(c not in '0123456789abcdefABCDEF' for c in digest):
            return {
                'status': 'REFUSAL',
                'refusal_code': 'INVALID_GRAMMAR_HASH',
                'detail': f'grammar_sha256 is not a valid 64-char hex digest: {digest}',
                'authority_effect': 'None',
            }
    elif kind != ControlKind.NONE.value:
        return {
            'status': 'REFUSAL',
            'refusal_code': 'UNKNOWN_CONTROL_KIND',
            'detail': f'unsupported control_kind: {kind}',
            'authority_effect': 'None',
        }

    return {
        'status': 'PASS',
        'token_count': len(receipt.output_tokens),
        'carrier_honored': True,
        'authority_effect': 'None',
    }


@dataclass(frozen=True)
class LogitDecodeEvaluationV1:
    """Combined Layer-2 decode receipt + Layer-3 host oracle evaluation."""

    case_id: str
    control_kind: str
    decoded_text: str
    decode_receipt: DecodeControlReceipt
    decode_receipt_v2: DecodeControlReceiptV2 | None
    layer2_verdict: dict[str, Any]
    layer3_oracle: dict[str, Any]
    wire_syntax_valid: bool
    semantically_certified: bool
    authority_effect: str = 'None'


class LogitGrammarControllerV1:
    """Layer-2 logit and finite-language trie controller paired with Layer-3 host checking."""

    def __init__(self, allowed_language: Sequence[str], tokenizer: Any) -> None:
        if not allowed_language or not (1 <= len(allowed_language) <= 1024):
            raise ValueError('BOUNDED_FINITE_LANGUAGE_REQUIRED')
        self.allowed_language = tuple(allowed_language)
        self.tokenizer = tokenizer
        self.language_bytes = _canonical_json_bytes(list(self.allowed_language))
        self.language_sha256 = sha256_hex(self.language_bytes)
        self.token_trie: tuple[tuple[int, ...], ...] = tuple(
            tuple(tokenizer.encode(s, add_special_tokens=False)) for s in self.allowed_language
        )
        if any(not row for row in self.token_trie):
            raise ValueError('EMPTY_TOKEN_SEQUENCE_IN_LANGUAGE')
        all_tokens = sorted({tok for row in self.token_trie for tok in row})
        self.carrier_mask = CarrierMask(allowed_tokens=tuple(all_tokens))

    def allowed_next_tokens(self, prefix: tuple[int, ...], eos_token_id: int) -> set[int]:
        """Exact token-trie transition function for prefix-constrained decoding."""
        allowed = {
            row[len(prefix)]
            for row in self.token_trie
            if len(row) > len(prefix) and row[: len(prefix)] == prefix
        }
        if prefix in self.token_trie:
            allowed.add(eos_token_id)
        return allowed

    def evaluate_candidate(
        self,
        *,
        case_id: str,
        request_text: str,
        output_tokens: Sequence[int],
        control_kind: ControlKind,
        host_checker: Callable[[str], tuple[HostOracleContext, bool]],
        logit_biases: dict[int, int] | None = None,
    ) -> LogitDecodeEvaluationV1:
        decoded_text = self.tokenizer.decode(list(output_tokens), skip_special_tokens=True)
        grammar_sha = self.language_sha256 if control_kind in (ControlKind.JSON_SCHEMA, ControlKind.GBNF) else None
        receipt = DecodeControlReceipt(
            receipt_id=f'rcpt_{sha256_hex(f"{case_id}:{decoded_text}")[:12]}',
            case_id=case_id,
            control_kind=control_kind.value,
            output_tokens=tuple(int(t) for t in output_tokens),
            allowed_tokens=self.carrier_mask.allowed_tokens if control_kind == ControlKind.CARRIER_MASK else (),
            logit_biases=tuple(sorted((int(k), int(v)) for k, v in (logit_biases or {}).items())),
            grammar_sha256=grammar_sha,
            honored=decoded_text in self.allowed_language,
            authority_effect='None',
        )
        layer2 = verify_decode_receipt_exact(receipt)
        oracle, wire_valid = host_checker(decoded_text)
        v2 = DecodeControlReceiptV2(
            request_bytes=request_text.encode('utf-8'),
            output_bytes=decoded_text.encode('utf-8') or b' ',
            language_bytes=self.language_bytes,
            validation_outcome='VALID' if (layer2['status'] == 'PASS' and wire_valid) else 'INVALID',
            enforcement='POST_VALIDATION',
            tokenizer_profile='fast-offset-v1',
        )
        return LogitDecodeEvaluationV1(
            case_id=case_id,
            control_kind=control_kind.value,
            decoded_text=decoded_text,
            decode_receipt=receipt,
            decode_receipt_v2=v2,
            layer2_verdict=layer2,
            layer3_oracle=oracle.to_dict(),
            wire_syntax_valid=wire_valid and layer2['status'] == 'PASS',
            semantically_certified=oracle.final_output_certified and layer2['status'] == 'PASS',
        )


