"""Stage `tokenize`: word-level vocabulary from the training split.

Input tokens are AlephIR prefix tokens (rare ones -> <unk>); output tokens are lemma
names, one token each ("L:" prefix), so a decoded name is always a real corpus name.

AuthorityEffect: None.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Any

from .manifest import GzJsonlWriter, StageResult, read_jsonl, sha256_file, write_json

SPECIAL = ["<pad>", "<unk>", "<sep>", "<eos>"]


def stage(work: Path, cfg: dict[str, Any], dataset: Path):
    def fn(out: Path) -> StageResult:
        cin: Counter[str] = Counter()
        cout: Counter[str] = Counter()
        for r in read_jsonl(dataset):
            if r["split"] == "train":
                cin.update(r["input"])
                cout.update(r["labels"])
        min_f = cfg["min_input_freq"]
        vin = sorted(t for t, c in cin.items() if c >= min_f)
        vout = sorted(cout)
        vocab = SPECIAL + vin + ["L:" + l for l in vout]
        write_json(out / "vocab.json", {"tokens": vocab, "n_input": len(vin), "n_lemma": len(vout),
                                         "first_lemma_id": len(SPECIAL) + len(vin)})
        idx = {t: i for i, t in enumerate(vocab)}
        w = GzJsonlWriter(out / "tokens.jsonl.gz")
        unk = oov_lab = 0
        for r in read_jsonl(dataset):
            ids = [idx.get(t, 1) for t in r["input"]]
            unk += sum(1 for i in ids if i == 1)
            labs = [idx["L:" + l] for l in r["labels"] if "L:" + l in idx]
            oov_lab += len(r["labels"]) - len(labs)
            w.write({"id": r["id"], "split": r["split"], "x": ids, "y": labs})
        w.close()
        facts = {"vocab_size": len(vocab), "input_vocab": len(vin), "lemma_vocab": len(vout),
                 "unk_input_tokens": unk, "labels_outside_lemma_vocab": oov_lab,
                 "tokenizer_sha256": sha256_file(out / "vocab.json")}
        return StageResult({"vocab": out / "vocab.json", "tokens": out / "tokens.jsonl.gz"}, facts)
    return fn
