"""CLI for the first local LLM factory.

  python -m experiments.first_llm run --config configs/gen1_smoke.json --work WORK
  python -m experiments.first_llm suggest --model WORK/.../model_trained.pt --shard X.jsonl --name Thm
  python -m experiments.first_llm infer-worker ...      (used by `run`, fresh process)

Run from omega_engine/alephir (so `aleph_ir` imports). AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

from . import build as build_mod
from . import evaluate, extract, preflight, train, validate
from . import tokenize_stage
from .export_infer import export_stage, load_bundle, run_suggestions
from .manifest import StageRefused, StageResult, read_jsonl, run_stage, sha256_file, write_json

STAGES = ["preflight", "extract", "build", "validate", "tokenize", "train", "export", "infer",
          "baselines", "eval-retrieval", "eval-lean"]
ALEPHIR = Path(__file__).resolve().parents[2]
REPO = ALEPHIR.parents[1]


def _defaults(cfg: dict[str, Any]) -> dict[str, Any]:
    tools = cfg.setdefault("tools", {})
    tools.setdefault("lean", shutil.which("lean") or "lean")
    tools.setdefault("exporter", str(REPO / "fm/lean/.lake/build/bin/aleph-export-ir"))
    tools.setdefault("engine", str(REPO / "src/alephir/target/release/aleph-ir"))
    return cfg


def _out(m: dict[str, Any], key: str) -> Path:
    return Path(m["outputs"][key]["path"])


def cmd_run(a) -> int:
    cfg = _defaults(json.loads(Path(a.config).read_text()))
    work = Path(a.work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    gen = cfg["generation"]
    t = cfg["tools"]
    record: dict[str, Any] = {"generation": gen, "config_path": str(a.config), "config_sha256": sha256_file(Path(a.config)),
                              "started_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "stages": {}}
    gpath = work / "generations" / f"{gen}.json"

    def note(name: str, m: dict[str, Any]) -> dict[str, Any]:
        record["stages"][name] = {"cache_key": m["cache_key"], "status": m["status"], "reused": m["reused"],
                                  "wall_seconds": m["wall_seconds"], "peak_rss_mb": m["peak_rss_mb"],
                                  "facts": m.get("facts", {}), "outputs": {k: v["path"] for k, v in m.get("outputs", {}).items()}}
        write_json(gpath, record)
        print(f"[{gen}] {name}: {'reused' if m['reused'] else m['status']} ({m['wall_seconds']} s)", flush=True)
        return m

    until = STAGES.index(a.until) if a.until else len(STAGES) - 1
    try:
        pf = note("preflight", run_stage(work, "preflight", {"tools": t, "envelope": cfg.get("envelope", {}), "nonce": time.strftime("%Y%m%d%H")}, {},
                                          preflight.stage(work, {**t, "envelope": cfg.get("envelope", {})})))
        env = pf["facts"]["envelope"]
        if until < 1:
            return 0
        ecfg = {"roots": cfg["roots"], "target_prefixes": cfg["target_prefixes"], **{k: t[k] for k in ("lean", "exporter")},
                "shard_store": str(work / "shards")}
        if cfg.get("existing_export"):
            ecfg["existing_export"] = cfg["existing_export"]
        ex = note("extract", run_stage(work, "extract", ecfg, {"exporter": Path(t["exporter"])}, extract.stage(work, ecfg)))
        if until < 2:
            return 0
        bcfg = {"target_prefixes": cfg["target_prefixes"], "builder": "premise-pair/v1"}
        binputs = {"corpus": None, "shards": work / "shards"}
        if cfg.get("reserved_families_file"):
            rf = (Path(a.config).parent / cfg["reserved_families_file"]).resolve()
            bcfg["reserved_families_file"] = str(rf)
            binputs["reserved"] = rf
        bd = note("build", run_stage(work, "build", bcfg, {**binputs, "corpus": _out(ex, "corpus")},
                                     build_mod.stage(work, bcfg, _out(ex, "corpus"))))
        if until < 3:
            return 0
        vcfg = dict(cfg["validate"])
        extra = {k: (Path(a.config).parent / v).resolve() for k, v in cfg.get("evidence", {}).items()}
        va = note("validate", run_stage(work, "validate", vcfg, {"pairs": _out(bd, "pairs"), **extra},
                                        validate.stage(work, vcfg, _out(bd, "pairs"), extra)))
        if until < 4:
            return 0
        tcfg = dict(cfg["tokenize"])
        tk = note("tokenize", run_stage(work, "tokenize", tcfg, {"dataset": _out(va, "dataset")},
                                        tokenize_stage.stage(work, tcfg, _out(va, "dataset"))))
        if until < 5:
            return 0
        prof = dict(cfg["profiles"][cfg["profile"]])
        prof.setdefault("max_rss_mb", env.get("train_max_rss_mb"))
        resume = None
        if cfg.get("continue_from_generation"):
            prev = json.loads((work / "generations" / f"{cfg['continue_from_generation']}.json").read_text())
            resume = Path(prev["stages"]["train"]["outputs"]["last"]).parent
            prof["continue_from"] = prev["stages"]["train"]["cache_key"]
        inputs = {"vocab": _out(tk, "vocab"), "tokens": _out(tk, "tokens")}
        if resume is not None:
            inputs["resume"] = resume / "last.pt"
        tr = note("train", run_stage(work, "train", {"profile": cfg["profile"], **prof}, inputs,
                                     train.stage(work, prof, _out(tk, "vocab"), _out(tk, "tokens"), resume)))
        if until < 6:
            return 0
        ident = {"generation": gen, "profile": cfg["profile"], "dataset_sha256": va["outputs"]["dataset"]["sha256"],
                 "train_cache_key": tr["cache_key"]}
        xp = note("export", run_stage(work, "export", {"ident": ident}, {"best": _out(tr, "best"), "init": _out(tr, "init"),
                                                                       "vocab": _out(tk, "vocab")},
                                      export_stage(work, {}, _out(tr, "best"), _out(tr, "init"), _out(tk, "vocab"), ident)))
        if until < 7:
            return 0
        bcfg2 = {"max_eval_targets": cfg["eval"]["max_eval_targets"], "random_salt": cfg["eval"]["random_salt"]}
        bl = run_stage(work, "baselines", bcfg2, {"dataset": _out(va, "dataset"), "eval": _out(va, "eval_targets"),
                                                  "corpus": _out(ex, "corpus"), "theorems": _out(bd, "theorems")},
                       evaluate.baselines_stage(work, bcfg2, _out(va, "dataset"), _out(va, "eval_targets"),
                                                _out(ex, "corpus"), _out(bd, "theorems")))
        # infer in a fresh process, offline when the machine allows it
        icfg = {"k": evaluate.K, "offline": cfg["eval"].get("offline", True)}

        def infer_fn(out: Path) -> StageResult:
            facts = {}
            outs = {}
            for cond, key in (("L", "model_trained"), ("L0", "model_untrained")):
                dst = out / f"suggest_{cond}.jsonl.gz"
                cmd = [sys.executable, "-m", "experiments.first_llm", "infer-worker", "--model", str(_out(xp, key)),
                       "--dataset", str(_out(va, "dataset")), "--pools", str(_out(bl, "pools")), "--out", str(dst)]
                offline = False
                if icfg["offline"] and shutil.which("unshare"):
                    if subprocess.run(["unshare", "-rn", "true"]).returncode == 0:
                        cmd = ["unshare", "-rn"] + cmd
                        offline = True
                envv = {k: v for k, v in os.environ.items() if "proxy" not in k.lower()}
                p = subprocess.run(cmd, capture_output=True, text=True, cwd=str(ALEPHIR), env=envv, timeout=7200)
                if p.returncode != 0:
                    raise StageRefused("infer-failed", p.stderr[-1500:])
                facts[cond] = {**json.loads(p.stdout.strip().splitlines()[-1]), "fresh_process": True,
                               "network_namespace_isolated": offline}
                outs[f"suggest_{cond}"] = dst
            return StageResult(outs, facts)
        inf = note("infer", run_stage(work, "infer", icfg, {"model_trained": _out(xp, "model_trained"),
                                                            "model_untrained": _out(xp, "model_untrained"),
                                                            "pools": _out(bl, "pools")}, infer_fn))
        note("baselines", bl)
        sugg = {"L": _out(inf, "suggest_L"), "L0": _out(inf, "suggest_L0")}

        def ret_fn(out: Path) -> StageResult:
            met = evaluate.retrieval_metrics(_out(bl, "baselines"), sugg)
            write_json(out / "retrieval.json", met)
            return StageResult({"retrieval": out / "retrieval.json"}, met)
        note("eval-retrieval", run_stage(work, "eval-retrieval", {"k": evaluate.K},
                                         {"baselines": _out(bl, "baselines"), **sugg}, ret_fn))
        if until < 10:
            return 0
        lcfg = {**cfg["lean_eval"], "lean": t["lean"]}
        note("eval-lean", run_stage(work, "eval-lean", lcfg, {"baselines": _out(bl, "baselines"), **sugg,
                                                              "probe": Path(__file__).parent / "lean" / "LemmaProbe.lean"},
                                    evaluate.lean_stage(work, lcfg, _out(bl, "baselines"), sugg)))
        record["status"] = "ok"
    except StageRefused as e:
        record["status"] = f"refused:{e.reason}"
        record["detail"] = e.detail
        print(f"[{gen}] REFUSED {e.reason}: {e.detail[:500]}", flush=True)
    record["finished_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    write_json(gpath, record)
    return 0 if record["status"] == "ok" else 2


def cmd_infer_worker(a) -> int:
    pools = {k: set(v) for k, v in json.loads(Path(a.pools).read_text()).items()}
    facts = run_suggestions(Path(a.model), Path(a.dataset), sorted(pools), pools, a.k, Path(a.out))
    print(json.dumps(facts))
    return 0


def cmd_suggest(a) -> int:
    """Owner-facing: one theorem in, up to k lemma names out."""
    from .serialize import tokens
    from .model import suggest
    model, b = load_bundle(Path(a.model))
    vocab = b["vocab"]
    idx = {t: i for i, t in enumerate(vocab)}
    if a.tree_json:
        tree = json.loads(Path(a.tree_json).read_text())
    else:
        tree = next(r["type_tree"] for r in read_jsonl(Path(a.shard)) if r["name"] == a.name)
    toks = tokens(tree)
    ids = suggest(model, [idx.get(x, 1) for x in toks], b["first_lemma_id"], idx["<sep>"], -1, a.k)
    print(json.dumps({"input_tokens": len(toks), "suggestions": [vocab[i][2:] for i in ids],
                      "model": b["identity"]}, indent=1))
    return 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="first_llm")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--config", required=True)
    r.add_argument("--work", required=True)
    r.add_argument("--until", choices=STAGES)
    w = sub.add_parser("infer-worker")
    for k in ("model", "dataset", "pools", "out"):
        w.add_argument(f"--{k}", required=True)
    w.add_argument("--k", type=int, default=8)
    s = sub.add_parser("suggest")
    s.add_argument("--model", required=True)
    s.add_argument("--shard")
    s.add_argument("--name")
    s.add_argument("--tree-json")
    s.add_argument("--k", type=int, default=8)
    a = ap.parse_args(argv)
    return {"run": cmd_run, "infer-worker": cmd_infer_worker, "suggest": cmd_suggest}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
