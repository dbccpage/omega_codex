"""A small decoder-only transformer (GPT style), plain PyTorch.

AuthorityEffect: None.
"""
from __future__ import annotations

import math
from typing import Any

import torch
from torch import nn


class Block(nn.Module):
    def __init__(self, d: int, h: int, drop: float):
        super().__init__()
        self.ln1 = nn.LayerNorm(d)
        self.att = nn.MultiheadAttention(d, h, dropout=drop, batch_first=True)
        self.ln2 = nn.LayerNorm(d)
        self.mlp = nn.Sequential(nn.Linear(d, 4 * d), nn.GELU(), nn.Linear(4 * d, d), nn.Dropout(drop))

    def forward(self, x, mask, pad):
        y = self.ln1(x)
        a, _ = self.att(y, y, y, attn_mask=mask, key_padding_mask=pad, need_weights=False)
        x = x + a
        return x + self.mlp(self.ln2(x))


class TinyGPT(nn.Module):
    def __init__(self, vocab: int, d: int, layers: int, heads: int, ctx: int, drop: float = 0.1):
        super().__init__()
        self.cfg = {"vocab": vocab, "d": d, "layers": layers, "heads": heads, "ctx": ctx, "drop": drop}
        self.tok = nn.Embedding(vocab, d)
        self.pos = nn.Embedding(ctx, d)
        self.blocks = nn.ModuleList(Block(d, heads, drop) for _ in range(layers))
        self.ln = nn.LayerNorm(d)
        self.head = nn.Linear(d, vocab, bias=False)
        self.head.weight = self.tok.weight
        for emb in (self.tok, self.pos):
            nn.init.normal_(emb.weight, std=0.02)

    def forward(self, ids, pad):
        n = ids.shape[1]
        mask = torch.triu(torch.ones((n, n), dtype=torch.bool), diagonal=1)
        x = self.tok(ids) + self.pos(torch.arange(n).unsqueeze(0))
        for b in self.blocks:
            x = b(x, mask, pad)
        return self.head(self.ln(x))


def n_params(m: nn.Module) -> int:
    return sum(p.numel() for p in m.parameters())


def build(cfg: dict[str, Any]) -> TinyGPT:
    return TinyGPT(cfg["vocab"], cfg["d"], cfg["layers"], cfg["heads"], cfg["ctx"], cfg.get("drop", 0.1))


@torch.no_grad()
def suggest(model: TinyGPT, x: list[int], first_lemma: int, sep: int, eos: int, k: int = 8,
            allowed: set[int] | None = None) -> list[int]:
    """Greedy decoding restricted to lemma tokens (and <eos>), no repeats."""
    model.eval()
    seq = x[: model.cfg["ctx"] - k - 1] + [sep]
    chosen: list[int] = []
    for _ in range(k):
        ids = torch.tensor([seq])
        logits = model(ids, torch.zeros_like(ids, dtype=torch.bool))[0, -1]
        bad = torch.ones_like(logits, dtype=torch.bool)
        bad[first_lemma:] = False
        bad[eos] = False
        for c in chosen:
            bad[c] = True
        if allowed is not None:
            keep = torch.zeros_like(bad)
            keep[list(allowed)] = True
            keep[eos] = True
            bad |= ~keep
        logits[bad] = -math.inf
        nxt = int(torch.argmax(logits))
        if nxt == eos or logits[nxt] == -math.inf:
            break
        chosen.append(nxt)
        seq.append(nxt)
    return chosen
