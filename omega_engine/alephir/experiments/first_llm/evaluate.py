"""Stages `baselines`, `eval-retrieval` and `eval-lean` (matched budget k = 8).

Conditions: N (no lemmas), R8 (random eligible, same statement-size quarter), P8 (the
most frequent training labels, the popularity control), M8 (BM25
over statement constants, reusing retrieval_eval helpers), L0 (untrained model), L
(trained model), O (observed dependencies: an oracle baseline, not an upper bound).
Lean decides every proof; the probe is lean/LemmaProbe.lean.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
import random
import subprocess
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from aleph_ir.infrastructure.retrieval_eval import _bm25_score, _build_idf

from .extract import closure
from .manifest import GzJsonlWriter, StageRefused, StageResult, read_jsonl, write_json

HERE = Path(__file__).resolve().parent
K = 8

FALSE_STATEMENTS = [
    "False", "2 < 1", "(1 : Nat) = 2", "∀ n : Nat, n = 0", "∃ n : Nat, n < 0", "∀ n : Nat, n + 1 = n",
    "(3 : Int) < -3", "∀ (l : List Nat), l = []", "[1, 2] = [2, 1]", "∀ a b : Nat, a - b = b - a",
    "∀ n : Nat, 2 * n = n", "(10 : Nat) % 3 = 2", "∀ x : Bool, x = true", "¬ (0 : Nat) = 0",
    "∀ (a : Nat), a < a", "(5 : Nat) ∣ 7", "∀ (l : List Nat), l.length = 1", "true = false",
    "∀ n : Nat, n ≤ 3", "(2 : Nat) ^ 3 = 9",
]


def pools_for(eval_rows: list[dict[str, Any]], corpus: dict[str, Any], thm: dict[str, Any]) -> dict[str, set[str]]:
    by_mod: dict[str, list[str]] = defaultdict(list)
    for n, t in thm.items():
        by_mod[t["module"]].append(n)
    memo: dict[str, set[str]] = {}
    out = {}
    for r in eval_rows:
        m = r["module"]
        if m not in memo:
            mods = set(closure(corpus["imports"].get(m, []), corpus["imports"])) - {m}
            memo[m] = {n for mm in mods for n in by_mod.get(mm, [])}
        out[r["id"]] = memo[m]
    return out


def _seed(text: str) -> int:
    return int(hashlib.sha256(text.encode()).hexdigest()[:16], 16)


def baselines_stage(work: Path, cfg: dict[str, Any], dataset: Path, eval_targets: Path, corpus_p: Path, thm_p: Path):
    def fn(out: Path) -> StageResult:
        corpus = json.loads(corpus_p.read_text())
        thm = json.loads(thm_p.read_text())
        ids = set(json.loads(eval_targets.read_text())["targets"][: cfg["max_eval_targets"]])
        rows = [r for r in read_jsonl(dataset) if r["id"] in ids]
        pools = pools_for(rows, corpus, thm)
        docs = [{"name": n, "c": t["consts"]} for n, t in thm.items()]
        idf = _build_idf(docs, "c")
        avgdl = sum(len(d["c"]) for d in docs) / max(1, len(docs))
        lens = sorted(t["len"] for t in thm.values())
        qs = [lens[int(f * (len(lens) - 1))] for f in (0.25, 0.5, 0.75)]
        quart = lambda n: sum(1 for q in qs if n > q)
        popular: Counter[str] = Counter()
        for r in read_jsonl(dataset):
            if r["split"] == "train":
                popular.update(r["labels_all"])
        ranked = [n for n, _ in sorted(popular.items(), key=lambda kv: (-kv[1], kv[0]))]
        w = GzJsonlWriter(out / "baselines.jsonl.gz")
        pool_sizes = []
        for r in sorted(rows, key=lambda x: x["id"]):
            pool = sorted(pools[r["id"]])
            pool_sizes.append(len(pool))
            q = sorted({t[2:] for t in r["input"] if t.startswith("c:")})
            scored = sorted(((-_bm25_score(q, thm[n]["consts"], idf, avgdl), n) for n in pool))
            m8 = [n for s, n in scored[:K] if s < 0]
            rng = random.Random(_seed(cfg["random_salt"] + r["id"]))
            same_q = [n for n in pool if quart(thm[n]["len"]) == quart(len(r["input"]))] or pool
            r8 = rng.sample(same_q, min(K, len(same_q)))
            w.write({"id": r["id"], "module": r["module"], "name": r["name"], "labels_all": r["labels_all"],
                     "N": [], "R8": sorted(r8), "M8": m8, "O": r["labels"][:K],
                     "P8": [n for n in ranked if n in pools[r["id"]]][:K]})
        w.close()
        write_json(out / "pools.json", {k: sorted(v) for k, v in pools.items()})
        pool_sizes.sort()
        return StageResult({"baselines": out / "baselines.jsonl.gz", "pools": out / "pools.json"},
                           {"targets": len(rows), "pool_p50": pool_sizes[len(pool_sizes) // 2] if pool_sizes else 0})
    return fn


def retrieval_metrics(baselines: Path, suggestion_files: dict[str, Path]) -> dict[str, Any]:
    sug = {c: {r["id"]: r for r in read_jsonl(p)} for c, p in suggestion_files.items()}
    acc: dict[str, Counter] = defaultdict(Counter)
    for b in read_jsonl(baselines):
        lab = set(b["labels_all"])
        conds = {c: b[c] for c in ("R8", "P8", "M8", "O")}
        for c, s in sug.items():
            conds[c] = s.get(b["id"], {}).get("lemmas", [])
        for c, lst in conds.items():
            hit = len(set(lst) & lab)
            acc[c]["n"] += 1
            acc[c]["recall_sum"] += hit / max(1, len(lab))
            acc[c]["prec_hits"] += hit
            acc[c]["given"] += len(lst)
            acc[c]["any_hit"] += 1 if hit else 0
    return {c: {"targets": a["n"], "recall@8": round(a["recall_sum"] / max(1, a["n"]), 4),
                "precision@8": round(a["prec_hits"] / max(1, a["given"]), 4),
                "hit_rate": round(a["any_hit"] / max(1, a["n"]), 4),
                "mean_given": round(a["given"] / max(1, a["n"]), 2)} for c, a in sorted(acc.items())}


def lean_stage(work: Path, cfg: dict[str, Any], baselines: Path, suggestion_files: dict[str, Path]):
    def fn(out: Path) -> StageResult:
        sug = {c: {r["id"]: r["lemmas"] for r in read_jsonl(p)} for c, p in suggestion_files.items()}
        base = sorted(read_jsonl(baselines), key=lambda b: b["id"])[: cfg["lean_targets"]]
        att = out / "attempts_in.jsonl"
        n_in = 0
        with open(att, "w") as f:
            def put(j):
                nonlocal n_in
                f.write(json.dumps(j) + "\n")
                n_in += 1
            for b in base:
                put({"id": b["id"], "module": b["module"], "name": b["name"], "condition": "N", "lemmas": [], "mode": "base"})
                for c in ("R8", "P8", "M8", "O"):
                    put({"id": b["id"], "module": b["module"], "name": b["name"], "condition": c, "lemmas": b[c], "mode": "full"})
                for c, s in sug.items():
                    put({"id": b["id"], "module": b["module"], "name": b["name"], "condition": c,
                         "lemmas": s.get(b["id"], []), "mode": "full"})
            ctl = base[: min(5, len(base))]
            for b in ctl:
                put({"id": b["id"], "module": b["module"], "name": b["name"], "condition": "CTRL_sorry", "lemmas": [], "mode": "sorry"})
                put({"id": b["id"], "module": b["module"], "name": b["name"], "condition": "CTRL_own_name",
                     "lemmas": [b["name"]], "mode": "full"})
            if base:
                b0 = base[0]
                for i, st in enumerate(FALSE_STATEMENTS):
                    put({"id": f"false-{i}", "module": b0["module"], "name": "", "condition": "CTRL_false",
                         "lemmas": b0["M8"], "mode": "false", "stmt": st})
        res = out / "attempts.jsonl"
        with open(res, "w") as fo:
            p = subprocess.run([cfg["lean"], "--run", str(HERE / "lean" / "LemmaProbe.lean"), str(att), str(cfg["heartbeats"])],
                               stdout=fo, stderr=subprocess.PIPE, timeout=cfg["lean_timeout_s"])
        rows = list(read_jsonl(res))
        if p.returncode != 0 or len(rows) != n_in:
            raise StageRefused("probe-failed", f"rc {p.returncode}, {len(rows)}/{n_in} rows; {p.stderr.decode()[-1500:]}")
        tally: dict[str, Counter] = defaultdict(Counter)
        ms: dict[str, int] = defaultdict(int)
        for r in rows:
            tally[r["condition"]][r["outcome"]] += 1
            ms[r["condition"]] += sum(t["ms"] for t in r.get("timings", []))
        def ran(c: str) -> bool:  # a control that never executed proves nothing
            return sum(tally[c].values()) > 0 and tally[c]["setup-failure"] == 0
        controls = {
            "sorry_never_counts": ran("CTRL_sorry") and tally["CTRL_sorry"]["proved"] == 0,
            "false_never_proved": ran("CTRL_false") and tally["CTRL_false"]["proved"] == 0 and sum(tally["CTRL_false"].values()) == len(FALSE_STATEMENTS),
            "own_name_dropped": ran("CTRL_own_name") and all(
                r.get("lemmas_kept") == [] for r in rows if r["condition"] == "CTRL_own_name"),
        }
        table = {c: {**dict(t), "attempts": sum(t.values()),
                     "proved_rate": round(t["proved"] / max(1, sum(t.values())), 4), "lean_ms": ms[c]}
                 for c, t in sorted(tally.items())}
        facts = {"targets": len(base), "attempts": n_in, "table": table, "controls": controls,
                 "heartbeats": cfg["heartbeats"]}
        if not all(controls.values()):
            raise StageRefused("negative-control-failed", json.dumps(controls))
        return StageResult({"attempts": res, "attempts_in": att}, facts)
    return fn
