from __future__ import annotations

import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Any

try:
    import torch
    import torch.nn.functional as F  # noqa: N812
    from torch import nn
except ImportError:  # pragma: no cover - optional open-weight dependency

    class _TorchStub:
        float32 = None

        class Module:
            pass

        class Tensor:
            pass

    torch = F = nn = _TorchStub()
# ============================================================================
# Deterministic Eager Micro-Transformer & Fast Offset Tokenizer for CI / Local Runs
# ============================================================================


class FastOffsetTokenizer:
    """Deterministic whitespace/symbol tokenizer with ``is_fast=True`` and character ``offset_mapping``."""

    is_fast = True

    def __init__(self, extra_tokens: Sequence[str] = ()) -> None:
        base_vocab = [
            '<pad>',
            '<eos>',
            '<unk>',
            '{',
            '}',
            '[',
            ']',
            ':',
            ',',
            '"status"',
            '"SOLVED"',
            '"kind"',
            '"product_sign"',
            '"cycle_sum"',
            '"commutation"',
            '"answer"',
            '"+"',
            '"-"',
            '"sign"',
            '"+1"',
            '"-1"',
            '"negative_count"',
            '"sum"',
            '"0"',
            '"1"',
            '"2"',
            '"3"',
            '"4"',
            '"5"',
            '"6"',
            '"-3"',
            '"-5"',
            '"1/2"',
            '"2/4"',
            'factors',
            'claims',
            'fluff',
            'noise',
            '+',
            '-',
            '+1',
            '-1',
        ]
        for tok in extra_tokens:
            if tok not in base_vocab:
                base_vocab.append(tok)
        self._id_to_tok = list(base_vocab)
        self._tok_to_id = {t: i for i, t in enumerate(self._id_to_tok)}
        self.eos_token_id = self._tok_to_id['<eos>']
        self.vocab_size = len(self._id_to_tok)

    def get_vocab(self) -> dict[str, int]:
        return dict(self._tok_to_id)

    def apply_chat_template(
        self,
        messages: Sequence[dict[str, str]],
        *,
        tokenize: bool = False,
        add_generation_prompt: bool = True,
    ) -> str:
        rendered = '\n'.join(f"{m['role']}: {m['content']}" for m in messages)
        if add_generation_prompt:
            rendered += '\nassistant: '
        return rendered

    def _scan(self, text: str) -> tuple[list[int], list[tuple[int, int]]]:
        ids: list[int] = []
        offsets: list[tuple[int, int]] = []
        idx = 0
        n = len(text)
        # Match longest known vocabulary token first, otherwise consume non-whitespace word/char
        sorted_tokens = sorted(
            (t for t in self._id_to_tok if t not in ('<pad>', '<eos>', '<unk>')),
            key=len,
            reverse=True,
        )
        while idx < n:
            if text[idx].isspace():
                idx += 1
                continue
            matched = None
            for cand in sorted_tokens:
                if text.startswith(cand, idx):
                    matched = cand
                    break
            if matched is not None:
                ids.append(self._tok_to_id[matched])
                offsets.append((idx, idx + len(matched)))
                idx += len(matched)
            else:
                end = idx + 1
                while end < n and not text[end].isspace():
                    if any(text.startswith(cand, end) for cand in sorted_tokens):
                        break
                    end += 1
                ids.append(self._tok_to_id['<unk>'])
                offsets.append((idx, end))
                idx = end
        if not ids:
            ids.append(self._tok_to_id['<unk>'])
            offsets.append((0, min(1, len(text))))
        return ids, offsets

    def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
        ids, _ = self._scan(text)
        if add_special_tokens:
            ids.append(self.eos_token_id)
        return ids

    def decode(self, token_ids: Sequence[int] | torch.Tensor, skip_special_tokens: bool = True) -> str:
        if isinstance(token_ids, torch.Tensor):
            token_ids = token_ids.tolist()
        pieces: list[str] = []
        for tid in token_ids:
            tok = self._id_to_tok[int(tid)] if 0 <= int(tid) < len(self._id_to_tok) else '<unk>'
            if skip_special_tokens and tok in ('<pad>', '<eos>'):
                continue
            pieces.append(tok)
        return ''.join(pieces)

    def __call__(
        self,
        text: str,
        *,
        return_tensors: str | None = None,
        return_offsets_mapping: bool = False,
        add_special_tokens: bool = False,
    ) -> dict[str, Any]:
        ids, offsets = self._scan(text)
        if add_special_tokens:
            ids.append(self.eos_token_id)
            offsets.append((0, 0))
        out: dict[str, Any] = {
            'input_ids': torch.tensor([ids], dtype=torch.long) if return_tensors == 'pt' else ids,
        }
        if return_offsets_mapping:
            out['offset_mapping'] = offsets
        return out


@dataclass
class _MicroCacheLayer:
    keys: torch.Tensor
    values: torch.Tensor


@dataclass
class _MicroPastKeyValues:
    layers: list[_MicroCacheLayer]


@dataclass
class _MicroCausalOutput:
    logits: torch.Tensor
    past_key_values: _MicroPastKeyValues | None = None
    attentions: tuple[torch.Tensor, ...] | None = None


@dataclass
class _MicroConfig:
    vocab_size: int
    hidden_size: int = 16
    num_attention_heads: int = 2
    num_hidden_layers: int = 2
    max_position_embeddings: int = 512
    _attn_implementation: str = 'eager'


class _EagerSelfAttention(nn.Module):
    def __init__(self, hidden_size: int, num_heads: int) -> None:
        super().__init__()
        self.hidden_size = hidden_size
        self.num_heads = num_heads
        self.head_dim = hidden_size // num_heads
        self.q_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.k_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.v_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.o_proj = nn.Linear(hidden_size, hidden_size, bias=False)

    def forward(
        self,
        hidden_states: torch.Tensor,
        *,
        attention_mask: torch.Tensor | None = None,
        past_layer: _MicroCacheLayer | None = None,
        use_cache: bool = False,
    ) -> tuple[torch.Tensor, _MicroCacheLayer | None, torch.Tensor]:
        bsz, q_len, _ = hidden_states.shape
        q = self.q_proj(hidden_states).view(bsz, q_len, self.num_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(hidden_states).view(bsz, q_len, self.num_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(hidden_states).view(bsz, q_len, self.num_heads, self.head_dim).transpose(1, 2)

        if past_layer is not None:
            k = torch.cat([past_layer.keys, k], dim=-2)
            v = torch.cat([past_layer.values, v], dim=-2)
        next_cache = _MicroCacheLayer(keys=k.clone(), values=v.clone()) if use_cache else None

        scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(self.head_dim)
        if attention_mask is not None:
            scores = scores + attention_mask
        probs = F.softmax(scores, dim=-1)
        context = torch.matmul(probs, v).transpose(1, 2).contiguous().view(bsz, q_len, self.hidden_size)
        attn_out = self.o_proj(context)
        return attn_out, next_cache, probs


class _EagerDecoderLayer(nn.Module):
    def __init__(self, hidden_size: int, num_heads: int) -> None:
        super().__init__()
        self.self_attn = _EagerSelfAttention(hidden_size, num_heads)
        self.mlp = nn.Linear(hidden_size, hidden_size, bias=False)

    def forward(
        self,
        hidden_states: torch.Tensor,
        *,
        attention_mask: torch.Tensor | None = None,
        past_layer: _MicroCacheLayer | None = None,
        use_cache: bool = False,
    ) -> tuple[torch.Tensor, _MicroCacheLayer | None, torch.Tensor]:
        attn_out, next_cache, probs = self.self_attn(
            hidden_states,
            attention_mask=attention_mask,
            past_layer=past_layer,
            use_cache=use_cache,
        )
        hidden = hidden_states + attn_out
        hidden = hidden + torch.tanh(self.mlp(hidden)) * 0.1
        return hidden, next_cache, probs


class _InnerBackbone(nn.Module):
    def __init__(self, config: _MicroConfig) -> None:
        super().__init__()
        self.embed_tokens = nn.Embedding(config.vocab_size, config.hidden_size)
        self.layers = nn.ModuleList(
            [
                _EagerDecoderLayer(config.hidden_size, config.num_attention_heads)
                for _ in range(config.num_hidden_layers)
            ]
        )


class PinnedEagerMicroCausalLM(nn.Module):
    """Real PyTorch eager-attention causal LM supporting both Llama/Qwen and Gemma-4 layouts.

    When ``gemma4_layout=True``, layers live under ``self.language_model.layers``;
    otherwise under ``self.model.layers``. Supports 4D causal attention masks,
    ``.self_attn.o_proj`` head hooks, layer residual hooks, ``past_key_values.layers``,
    and ``generate()`` with ``LogitsProcessorList``.
    """

    def __init__(self, vocab_size: int, *, gemma4_layout: bool = False, seed: int = 7) -> None:
        super().__init__()
        torch.manual_seed(seed)
        self.config = _MicroConfig(vocab_size=vocab_size)
        backbone = _InnerBackbone(self.config)
        if gemma4_layout:
            self.language_model = backbone
        else:
            self.model = backbone
        self._backbone = backbone
        self.lm_head = nn.Linear(self.config.hidden_size, vocab_size, bias=False)

    def _build_4d_causal_mask(self, q_len: int, kv_len: int, dtype: torch.dtype, device: torch.device) -> torch.Tensor:
        mask = torch.zeros((1, 1, q_len, kv_len), dtype=dtype, device=device)
        if q_len > 1:
            causal = torch.triu(
                torch.full((q_len, kv_len), float('-inf'), dtype=dtype, device=device),
                diagonal=kv_len - q_len + 1,
            )
            mask[0, 0] = causal
        return mask

    def forward(
        self,
        input_ids: torch.Tensor,
        *,
        past_key_values: _MicroPastKeyValues | None = None,
        use_cache: bool = False,
        output_attentions: bool = False,
        cache_position: torch.Tensor | None = None,  # noqa: ARG002
    ) -> _MicroCausalOutput:
        hidden = self._backbone.embed_tokens(input_ids)
        q_len = input_ids.shape[1]
        past_len = past_key_values.layers[0].keys.shape[-2] if past_key_values is not None else 0
        kv_len = past_len + q_len
        mask_4d = self._build_4d_causal_mask(q_len, kv_len, hidden.dtype, hidden.device)

        next_layers: list[_MicroCacheLayer] = []
        all_attns: list[torch.Tensor] = []
        for idx, layer in enumerate(self._backbone.layers):
            past_layer = past_key_values.layers[idx] if past_key_values is not None else None
            hidden, cache_layer, probs = layer(
                hidden,
                attention_mask=mask_4d,
                past_layer=past_layer,
                use_cache=use_cache,
            )
            if use_cache and cache_layer is not None:
                next_layers.append(cache_layer)
            if output_attentions:
                all_attns.append(probs)

        logits = self.lm_head(hidden)
        return _MicroCausalOutput(
            logits=logits,
            past_key_values=_MicroPastKeyValues(next_layers) if use_cache else None,
            attentions=tuple(all_attns) if output_attentions else None,
        )

    def generate(
        self,
        input_ids: torch.Tensor,
        *,
        max_new_tokens: int = 16,
        do_sample: bool = False,
        temperature: float = 1.0,
        use_cache: bool = True,
        logits_processor: Sequence[Callable[[torch.Tensor, torch.Tensor], torch.Tensor]] = (),
        pad_token_id: int = 0,  # noqa: ARG002
        eos_token_id: int = 1,
    ) -> torch.Tensor:
        seq = input_ids.clone()
        for _ in range(max_new_tokens):
            out = self.forward(seq, use_cache=use_cache)
            scores = out.logits[:, -1, :].clone()
            for proc in logits_processor:
                scores = proc(seq, scores)
            if do_sample and temperature > 0:
                probs = F.softmax(scores / float(temperature), dim=-1)
                next_tok = torch.multinomial(probs, num_samples=1)
            else:
                next_tok = scores.argmax(dim=-1, keepdim=True)
            seq = torch.cat([seq, next_tok], dim=1)
            if int(next_tok.item()) == eos_token_id:
                break
        return seq
