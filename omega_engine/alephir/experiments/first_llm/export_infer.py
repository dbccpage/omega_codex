"""Stages `export` and `infer`: a self-contained local model file, and suggestions.

`export` writes model.pt (fp32 weights + vocabulary + identities) and model_int8.pt
(PyTorch dynamic int8 quantization of the Linear layers), and checks both reload.
`infer` loads a model file in this process (run it as a fresh process) and writes up
to k lemma suggestions per target, plus validity against each target's candidate pool.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

import torch

from .manifest import GzJsonlWriter, StageResult, peak_rss_mb, read_jsonl, sha256_file, write_json
from .model import build, n_params, suggest

BUNDLE_SCHEMA = "first-llm.model-bundle/v1"


def export_stage(work: Path, cfg: dict[str, Any], ckpt: Path, init: Path, vocab_path: Path, ident: dict[str, Any]):
    def fn(out: Path) -> StageResult:
        vocab = json.loads(vocab_path.read_text())
        facts = {}
        outputs = {}
        for tag, src in (("trained", ckpt), ("untrained", init)):
            ck = torch.load(src, weights_only=False)
            bundle = {"schema": BUNDLE_SCHEMA, "model_cfg": ck["model_cfg"], "state_dict": ck["state_dict"],
                      "vocab": vocab["tokens"], "first_lemma_id": vocab["first_lemma_id"],
                      "identity": {**ident, "weights": tag, "source_sha256": sha256_file(src),
                                   "tokenizer_sha256": sha256_file(vocab_path)}}
            p = out / f"model_{tag}.pt"
            torch.save(bundle, p)
            m = load_bundle(p)[0]
            outputs[f"model_{tag}"] = p
            facts[f"{tag}_bytes"] = p.stat().st_size
            facts[f"{tag}_sha256"] = sha256_file(p)
            facts["params"] = n_params(m)
            if tag == "trained":
                q = torch.ao.quantization.quantize_dynamic(m, {torch.nn.Linear}, dtype=torch.qint8)
                qp = out / "model_trained_int8.pt"
                torch.save({"schema": BUNDLE_SCHEMA + "+int8-dynamic", "module": q, "vocab": vocab["tokens"],
                            "first_lemma_id": vocab["first_lemma_id"], "identity": bundle["identity"]}, qp)
                torch.load(qp, weights_only=False)
                outputs["model_trained_int8"] = qp
                facts["int8_bytes"] = qp.stat().st_size
        return StageResult(outputs, facts)
    return fn


def load_bundle(path: Path):
    b = torch.load(path, weights_only=False)
    if "module" in b:
        m = b["module"]
    else:
        m = build(b["model_cfg"])
        m.load_state_dict(b["state_dict"])
    m.eval()
    return m, b


def run_suggestions(model_path: Path, dataset: Path, eval_ids: list[str], pools: dict[str, set[str]],
                    k: int, out_path: Path) -> dict[str, Any]:
    t0 = time.time()
    model, b = load_bundle(model_path)
    startup = time.time() - t0
    vocab = b["vocab"]
    idx = {t: i for i, t in enumerate(vocab)}
    first, sep, eos = b["first_lemma_id"], idx["<sep>"], idx["<eos>"]
    want = set(eval_ids)
    w = GzJsonlWriter(out_path)
    n = valid = total = 0
    lat = []
    for r in read_jsonl(dataset):
        if r["id"] not in want:
            continue
        x = [idx.get(t, 1) for t in r["input"]]
        t1 = time.time()
        ids = suggest(model, x, first, sep, eos=-1, k=k)   # eos=-1: always fill k (matched budget)
        lat.append(time.time() - t1)
        names = [vocab[i][2:] for i in ids]
        pool = pools.get(r["id"], set())
        ok = [nm for nm in names if nm in pool]
        valid += len(ok)
        total += len(names)
        n += 1
        w.write({"id": r["id"], "raw": names, "lemmas": ok})
    w.close()
    lat.sort()
    return {"targets": n, "valid_name_rate": round(valid / max(1, total), 4), "startup_s": round(startup, 3),
            "latency_p50_ms": round(1000 * lat[len(lat) // 2], 2) if lat else None,
            "latency_max_ms": round(1000 * lat[-1], 2) if lat else None, "peak_rss_mb": peak_rss_mb(),
            "model_sha256": sha256_file(model_path)}
