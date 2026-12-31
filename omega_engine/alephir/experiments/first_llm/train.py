"""Stage `train`: train a TinyGPT profile on token files, CPU or GPU, resumable.

Loss only on the label part (after <sep>). Saves the initial weights too, so the
untrained condition L0 uses the same architecture, and so the report can show the
trained weights differ from the initial ones.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import random
import time
from pathlib import Path
from typing import Any

import torch
from torch.nn import functional as F

from .manifest import StageRefused, StageResult, peak_rss_mb, read_jsonl, sha256_file, write_json
from .model import build, n_params


def load_split(tokens: Path, split: str, ctx: int, sep: int, eos: int):
    rows = []
    for r in read_jsonl(tokens):
        if r["split"] != split or not r["y"]:
            continue
        seq = r["x"] + [sep] + r["y"] + [eos]
        if len(seq) > ctx:
            continue
        rows.append((seq, len(r["x"]) + 1))
    return rows


def batches(rows, bs, rng):
    idx = list(range(len(rows)))
    rng.shuffle(idx)
    # length-bucketed: sort inside shuffled pools of 20 batches, then shuffle batch order
    out = []
    for p in range(0, len(idx), bs * 20):
        pool = sorted(idx[p:p + bs * 20], key=lambda j: len(rows[j][0]))
        out.extend(pool[i:i + bs] for i in range(0, len(pool), bs))
    rng.shuffle(out)
    for b in out:
        yield [rows[j] for j in b]


def tensorize(batch):
    n = max(len(s) for s, _ in batch)
    ids = torch.zeros((len(batch), n), dtype=torch.long)
    tgt = torch.full((len(batch), n), -100, dtype=torch.long)
    pad = torch.ones((len(batch), n), dtype=torch.bool)
    for i, (s, start) in enumerate(batch):
        ids[i, :len(s)] = torch.tensor(s)
        pad[i, :len(s)] = False
        for t in range(start, len(s)):
            tgt[i, t - 1] = s[t]
    return ids, tgt, pad


def eval_loss(model, rows, bs):
    model.eval()
    tot, n = 0.0, 0
    with torch.no_grad():
        for i in range(0, len(rows), bs):
            ids, tgt, pad = tensorize(rows[i:i + bs])
            logits = model(ids, pad)
            loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), tgt.reshape(-1), ignore_index=-100, reduction="sum")
            tot += float(loss)
            n += int((tgt != -100).sum())
    model.train()
    return tot / max(1, n)


def stage(work: Path, cfg: dict[str, Any], vocab_path: Path, tokens: Path, resume_dir: Path | None = None):
    def fn(out: Path) -> StageResult:
        torch.manual_seed(cfg["seed"])
        rng = random.Random(cfg["seed"])
        torch.set_num_threads(cfg.get("threads", 4))
        vocab = json.loads(vocab_path.read_text())
        V = len(vocab["tokens"])
        sep, eos = vocab["tokens"].index("<sep>"), vocab["tokens"].index("<eos>")
        mcfg = {"vocab": V, "d": cfg["d"], "layers": cfg["layers"], "heads": cfg["heads"],
                "ctx": cfg["ctx"], "drop": cfg.get("drop", 0.1)}
        model = build(mcfg)
        P = n_params(model)
        if not (cfg.get("min_params", 0) <= P <= cfg.get("max_params", 10**12)):
            raise StageRefused("param-count-outside-profile", f"{P}")
        init_path = out / "init.pt"
        torch.save({"model_cfg": mcfg, "state_dict": model.state_dict()}, init_path)
        init_vec = torch.cat([p.detach().flatten().clone() for p in model.parameters()])
        opt = torch.optim.AdamW(model.parameters(), lr=cfg["lr"], weight_decay=0.01)
        start_epoch, log = 0, []
        mode = "fresh"
        rd = resume_dir if resume_dir is not None else out
        if (rd / "last.pt").exists():
            ck = torch.load(rd / "last.pt", weights_only=False)
            if ck["model_cfg"] == mcfg:
                model.load_state_dict(ck["state_dict"])
                opt.load_state_dict(ck["opt"])
                if rd == out:
                    log = ck.get("log", [])
                    start_epoch = len(log)
                    mode = f"resumed-after-epoch:{start_epoch}"
                else:
                    mode = f"continued-from:{sha256_file(rd / 'last.pt')}"
        train = load_split(tokens, "train", cfg["ctx"], sep, eos)
        val = load_split(tokens, "validation", cfg["ctx"], sep, eos)
        if len(train) < cfg.get("min_train_rows", 1):
            raise StageRefused("too-few-train-rows", str(len(train)))
        budget = cfg.get("max_rss_mb")
        t0 = time.time()
        tokens_seen = 0
        best = None
        for ep in range(start_epoch, cfg["epochs"]):
            model.train()
            tl, tn = 0.0, 0
            for b in batches(train, cfg["batch"], rng):
                ids, tgt, pad = tensorize(b)
                logits = model(ids, pad)
                loss = F.cross_entropy(logits.reshape(-1, V), tgt.reshape(-1), ignore_index=-100)
                opt.zero_grad()
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()
                tl += float(loss.detach()) * len(b)
                tn += len(b)
                tokens_seen += int((~pad).sum())
                if budget and peak_rss_mb() > budget:
                    raise StageRefused("resource", f"peak RSS {peak_rss_mb()} MB > {budget} MB")
            vl = eval_loss(model, val, cfg["batch"]) if val else None
            log.append({"epoch": ep + 1, "train_loss": round(tl / max(1, tn), 4),
                        "val_loss": round(vl, 4) if vl is not None else None,
                        "elapsed_s": round(time.time() - t0, 1)})
            torch.save({"model_cfg": mcfg, "state_dict": model.state_dict(), "opt": opt.state_dict(), "log": log},
                       out / "last.pt")
            if vl is not None and (best is None or vl < best):
                best = vl
                torch.save({"model_cfg": mcfg, "state_dict": model.state_dict()}, out / "best.pt")
        if not (out / "best.pt").exists():
            torch.save({"model_cfg": mcfg, "state_dict": model.state_dict()}, out / "best.pt")
        trained_vec = torch.cat([p.detach().flatten() for p in model.parameters()])
        diff = float(torch.linalg.vector_norm(trained_vec - init_vec))
        if diff == 0.0:
            raise StageRefused("weights-unchanged", "training did not change parameters")
        write_json(out / "train_log.json", log)
        facts = {"params": P, "train_rows": len(train), "val_rows": len(val), "epochs": cfg["epochs"],
                 "mode": mode, "tokens_seen": tokens_seen, "log": log, "param_l2_change": round(diff, 4),
                 "seconds": round(time.time() - t0, 1), "peak_rss_mb": peak_rss_mb(),
                 "best_val_loss": round(best, 4) if best is not None else None,
                 "checkpoint_bytes": (out / "best.pt").stat().st_size}
        return StageResult({"best": out / "best.pt", "init": init_path, "last": out / "last.pt",
                            "log": out / "train_log.json"}, facts)
    return fn
