"""Lemma-reuse experiment: corpus, retriever, job builder, supervisor, analysis.

AuthorityEffect: None.

Plan: omega_engine/alephir/docs/experiments/lemma-reuse-experiment-plan.md.
Runs from the omega_engine/alephir directory as
``python -m experiments.lemma_reuse.lemma_reuse <command> ...``.
No model, no network. Lean work is done by ``Runner.lean``.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import random
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Iterable

from aleph_ir.infrastructure.retrieval_eval import _build_idf, _bm25_score, _const_names

HERE = Path(__file__).resolve().parent
CONDITIONS = ["N", "M25", "M50", "M100", "R25", "R50", "R100", "O"]
FRACTIONS = {"25": 0.25, "50": 0.50, "100": 1.0}
CANDIDATES = 16
POOL = 32

_HELPER_SUBSTR = ("_simp_", "_private", ".proof_", ".match_", "._", "_sunfold", "_unfold")
_HELPER_LAST = re.compile(r"^(eq_\d+|eq_def|proof_\d+|match_\d+)$")


# ---------------------------------------------------------------- hashing


def h01(*parts: str) -> float:
    """Deterministic value in [0, 1) from SHA-256 of the joined parts."""
    d = hashlib.sha256("\x1f".join(parts).encode()).digest()
    return int.from_bytes(d[:8], "big") / 2**64


def hkey(*parts: str) -> str:
    return hashlib.sha256("\x1f".join(parts).encode()).hexdigest()


def statement_hash(level_params: list[Any], type_tree: Any) -> str:
    blob = json.dumps([level_params, type_tree], sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(blob.encode()).hexdigest()


def is_helper(name: str, is_private: bool) -> bool:
    if is_private:
        return True
    if any(s in name for s in _HELPER_SUBSTR):
        return True
    return bool(_HELPER_LAST.match(name.rsplit(".", 1)[-1]))


def family_of(module: str) -> str:
    return ".".join(module.split(".")[:3])


# ---------------------------------------------------------------- corpus


def build_corpus(export_dir: Path) -> dict[str, Any]:
    """Read export-ir-v2 records and receipts. Refuses anything not v2 / not 4.35.0."""
    imports: dict[str, list[str]] = {}
    theorems: dict[str, dict[str, Any]] = {}
    problems: list[str] = []
    for rec_path in sorted(export_dir.glob("*.receipt")):
        module = rec_path.name[: -len(".receipt")]
        receipts = [json.loads(l) for l in rec_path.read_text().splitlines() if l.strip().startswith("{")]
        r = next((x for x in receipts if x.get("kind") == "export_receipt"), None)
        if r is None or r.get("process_outcome") != "emitted":
            problems.append(f"{module}: no emitted receipt")
            continue
        if r.get("compiler_identity") != "4.35.0" or r.get("record_schema") != "export-ir-v2":
            problems.append(f"{module}: wrong lean or schema")
        if r.get("truncation") not in (None, False, {}, "none") and r.get("truncation", {}) != {}:
            if isinstance(r["truncation"], dict) and any(r["truncation"].values()):
                problems.append(f"{module}: truncated {r['truncation']}")
        imports[module] = [i["module"] for i in r.get("module_imports", [])]
        for line in (export_dir / f"{module}.jsonl").open():
            x = json.loads(line)
            if x.get("schema") != "export-ir-v2":
                problems.append(f"{module}: record not v2")
                continue
            if x["kind"] != "theorem":
                continue
            consts = _const_names(x["type_tree"])
            theorems[x["name"]] = {
                "module": module,
                "helper": is_helper(x["name"], bool(x.get("is_private_name"))),
                "tokens": consts,
                "nodes": x["tree_stats"]["type"]["nodes"],
                "deps_value": x.get("deps_value") or [],
                "statement_hash": statement_hash(x.get("level_params", []), x["type_tree"]),
            }
    return {"imports": imports, "theorems": theorems, "problems": problems}


def closure(imports: dict[str, list[str]], module: str) -> set[str]:
    """Transitive imports of module, excluding module itself."""
    seen: set[str] = set()
    stack = list(imports.get(module, []))
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(imports.get(m, []))
    seen.discard(module)
    return seen


def memory_modules(imports: dict[str, list[str]], module: str, frac: float, salt: str) -> list[str]:
    """Nested memories: a module is in the f-memory iff its salted hash is below f."""
    return sorted(m for m in closure(imports, module) if h01(salt, m) < frac)


# ---------------------------------------------------------------- L2a keys


def l2a_clusters(nf_json: dict[str, Any]) -> dict[str, int]:
    """Map declaration name -> L2a cluster index from `aleph-ir normal-forms` output.
    Refuses a cut-off listing."""
    res = nf_json.get("payload", nf_json)
    total = res.get("l2a_clusters_total")
    clusters = res.get("l2a_clusters", [])
    if total is None or total != len(clusters):
        raise SystemExit(f"normal-forms listing cut off: {len(clusters)} of {total}")
    out: dict[str, int] = {}
    for i, c in enumerate(clusters):
        members = c.get("members", [])
        if c.get("count", len(members)) != len(members):
            raise SystemExit(f"cluster {i} members cut off")
        for m in members:
            name = m["name"] if isinstance(m, dict) else m
            out[name] = i
    return out


# ---------------------------------------------------------------- retrieval


class Index:
    """BM25 over statement constant names for one memory (list of modules).
    Same formula as retrieval_eval._bm25_score; tests check equality."""

    def __init__(self, theorems: dict[str, dict[str, Any]], modules: Iterable[str], by_module: dict[str, list[str]]):
        self.names: list[str] = sorted(n for m in modules for n in by_module.get(m, []))
        self.tokens = {n: theorems[n]["tokens"] for n in self.names}
        docs = [{"t": self.tokens[n]} for n in self.names]
        self.idf = _build_idf(docs, "t")
        self.avgdl = sum(len(d["t"]) for d in docs) / max(1, len(docs))
        self.tf = {n: Counter(self.tokens[n]) for n in self.names}
        self.post: dict[str, list[str]] = defaultdict(list)
        for n in self.names:
            for t in self.tf[n]:
                self.post[t].append(n)
        sizes = sorted(theorems[n]["nodes"] for n in self.names)
        self.q = [sizes[len(sizes) * k // 4] for k in (1, 2, 3)] if sizes else [0, 0, 0]
        self.nodes = {n: theorems[n]["nodes"] for n in self.names}

    def score(self, query: list[str], n: str) -> float:
        tf, dl = self.tf[n], len(self.tokens[n])
        if not dl or not query:
            return 0.0
        k1, b = 1.5, 0.75
        s = 0.0
        for q in query:
            f = tf.get(q)
            if not f:
                continue
            s += self.idf.get(q, 0.0) * (f * (k1 + 1.0)) / (f + k1 * (1.0 - b + b * dl / max(1.0, self.avgdl)))
        return s

    def rank(self, query: list[str], banned: set[str], k: int) -> list[str]:
        cand: set[str] = set()
        for t in set(query):
            cand.update(self.post.get(t, ()))
        cand -= banned
        scored = [(-self.score(query, n), n) for n in cand]
        scored = [x for x in scored if x[0] < 0]
        scored.sort()
        return [n for _, n in scored[:k]]

    def quarter(self, n: str) -> int:
        v = self.nodes[n]
        return sum(v >= x for x in self.q)

    def random_pools(self, banned: set[str], rng: random.Random, size: int = POOL) -> list[list[str]]:
        """Seeded random lemmas per statement-size quarter. Runner.lean draws from these only after
        the matched M list has been filtered, one lemma per surviving lemma, same quarter."""
        pools: list[list[str]] = [[], [], [], []]
        for n in self.names:
            if n not in banned:
                pools[self.quarter(n)].append(n)
        return [rng.sample(p, min(size, len(p))) for p in pools]


def banned_for(target: str, info: dict[str, Any], theorems: dict[str, dict[str, Any]], l2a: dict[str, int]) -> set[str]:
    """Leak rules that need no Lean: same L2a key, generated / private helpers, self."""
    out = {n for n, t in theorems.items() if t["helper"]}
    out.add(target)
    c = l2a.get(target)
    if c is not None:
        out |= {n for n, ci in l2a.items() if ci == c}
    out |= {n for n, t in theorems.items() if t["statement_hash"] == info["statement_hash"]}
    return out


# ---------------------------------------------------------------- commands


def cmd_corpus(a: argparse.Namespace) -> None:
    c = build_corpus(Path(a.exports))
    Path(a.out).write_text(json.dumps(c))
    print(json.dumps({"modules": len(c["imports"]), "theorems": len(c["theorems"]), "problems": c["problems"][:50],
                      "problem_count": len(c["problems"])}))


def lean_env() -> dict[str, str]:
    e = dict(os.environ)
    e["LEAN_NUM_THREADS"] = "1"
    return e


def cmd_census(a: argparse.Namespace) -> None:
    """Run Runner.lean census on each target module, a few at a time."""
    mods = [l.strip() for l in Path(a.modules).read_text().split() if l.strip()]
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    todo = [m for m in mods if not (out / f"{m}.jsonl").exists()]
    running: list[tuple[str, subprocess.Popen]] = []
    while todo or running:
        while todo and len(running) < a.workers:
            m = todo.pop(0)
            f = (out / f"{m}.part").open("w")
            p = subprocess.Popen(["lean", "--run", str(HERE / "Runner.lean"), "census", m], stdout=f,
                                 stderr=subprocess.DEVNULL, env=lean_env())
            running.append((m, p))
        time.sleep(0.2)
        for m, p in list(running):
            if p.poll() is not None:
                running.remove((m, p))
                (out / f"{m}.part").rename(out / f"{m}.jsonl")


def load_census(d: Path) -> dict[str, dict[str, Any]]:
    out = {}
    for f in d.glob("*.jsonl"):
        for l in f.read_text().splitlines():
            x = json.loads(l)
            out[x["name"]] = x
    return out


def cmd_select(a: argparse.Namespace) -> None:
    corpus = json.loads(Path(a.corpus).read_text())
    census = load_census(Path(a.census))
    th = corpus["theorems"]
    eligible = sorted(n for n, x in census.items()
                      if x["usable"] and n in th and not th[n]["helper"])
    fams = sorted({family_of(th[n]["module"]) for n in eligible})
    split = {f: ("dev" if h01(a.split_salt, f) < a.dev_share else "test") for f in fams}
    picked: dict[str, list[str]] = {"dev": [], "test": []}
    per_module: Counter[str] = Counter()
    order = sorted(eligible, key=lambda n: hkey(a.pick_salt, n))
    want = {"dev": a.dev, "test": a.test}
    for n in order:
        m = th[n]["module"]
        s = split[family_of(m)]
        if len(picked[s]) >= want[s] or per_module[m] >= a.per_module:
            continue
        picked[s].append(n)
        per_module[m] += 1
    sel = {"eligible": len(eligible), "families": split, "dev": sorted(picked["dev"]),
           "test": sorted(picked["test"]), "per_module_cap": a.per_module,
           "split_salt": a.split_salt, "pick_salt": a.pick_salt, "dev_share": a.dev_share}
    Path(a.out).write_text(json.dumps(sel, indent=1))
    print(json.dumps({"eligible": len(eligible), "families": len(fams),
                      "dev_families": sum(v == "dev" for v in split.values()),
                      "dev": len(picked["dev"]), "test": len(picked["test"])}))


def conditions_for(target: str, corpus: dict[str, Any], l2a: dict[str, int], mem_salt: str, seed: str,
                   cache: dict[tuple[str, str], Index], by_module: dict[str, list[str]],
                   helpers: set[str], hash_to_names: dict[str, set[str]],
                   build_s: list[float]) -> list[dict[str, Any]]:
    th = corpus["theorems"]
    info = th[target]
    module = info["module"]
    banned = set(helpers)
    banned.add(target)
    c = l2a.get(target)
    if c is not None:
        banned |= {n for n, ci in l2a.items() if ci == c}
    banned |= hash_to_names.get(info["statement_hash"], set())
    for fk, f in FRACTIONS.items():
        key = (module, fk)
        if key not in cache:  # one-time index cost, reported separately
            b0 = time.process_time()
            cache[key] = Index(th, memory_modules(corpus["imports"], module, f, mem_salt), by_module)
            build_s[0] += time.process_time() - b0
    conds: list[dict[str, Any]] = [{"name": "N", "candidates": [], "retrieval_cpu_s": 0.0}]
    for fk in FRACTIONS:
        idx = cache[(module, fk)]
        t0 = time.process_time()
        m = idx.rank(info["tokens"], banned, CANDIDATES)
        t1 = time.process_time()
        rng = random.Random(hkey(seed, target, fk))
        pools = idx.random_pools(banned, rng)
        t2 = time.process_time()
        conds.append({"name": f"M{fk}", "candidates": m, "retrieval_cpu_s": t1 - t0,
                      "quarters": {n: idx.quarter(n) for n in m}})
        conds.append({"name": f"R{fk}", "candidates": [], "retrieval_cpu_s": t2 - t1, "match": f"M{fk}",
                      "pools": pools, "quarters": {n: q for q, p in enumerate(pools) for n in p}})
    mem100 = set(cache[(module, "100")].names)
    o = sorted(d for d in info["deps_value"] if d in mem100 and d not in banned)[:CANDIDATES]
    conds.append({"name": "O", "candidates": o, "retrieval_cpu_s": 0.0})
    order = {n: i for i, n in enumerate(CONDITIONS)}
    conds.sort(key=lambda x: order[x["name"]])
    return conds


SUPPORT_MODULES = ["Init.Grind", "Init.Omega"]


def _t(label: str, tactic: str, script: str) -> dict[str, str]:
    return {"label": label, "tactic": tactic, "script": script}


_BASE_V1 = [_t("1", "simp", "intros; simp"), _t("2", "omega", "intros; omega"), _t("3", "grind", "intros; grind")]
_APPLY = _t("4", "", "intros; apply {l} <;> assumption")
_J5 = _t("5", "simp", "intros; simp [{ls}]")
_J6 = _t("6", "grind", "intros; grind [{ls}]")
# closers tried on the goals a lemma leaves behind
_CLOSE = "(first | assumption | rfl | omega | (simp_all; done) | grind)"

# v1 is the step list of section 7 of the plan. Later entries are development-only tuning candidates.
# Every new closer or goal-splitting move used with lemmas also has a lemma-free base step, so
# condition N keeps the same tactics.
RECIPES: dict[str, dict[str, list[dict[str, str]]]] = {
    "v1": {"base": _BASE_V1, "per_lemma": [_APPLY], "joined": [_J5, _J6]},
    "v2": {
        "base": _BASE_V1 + [_t("1b", "simp", "intros; simp_all"),
                            _t("1c", "simp", "intros; (first | constructor | ext) <;> simp_all <;> omega")],
        "per_lemma": [_APPLY,
                      _t("4a", "", "intros; apply {l} <;> " + _CLOSE),
                      _t("4r", "", "intros; rw [{l}] <;> " + _CLOSE),
                      _t("4l", "", "intros; rw [← {l}] <;> " + _CLOSE),
                      _t("4h", "", "intros; have := @{l}; simp_all <;> omega")],
        "joined": [_J5, _t("5a", "simp", "intros; simp_all [{ls}]"),
                   _t("5c", "simp", "intros; (first | constructor | ext) <;> simp_all [{ls}] <;> omega"), _J6],
    },
}


def support_imports(imports: dict[str, list[str]], module: str,
                    memo: dict[str, set[str]] | None = None) -> list[str]:
    """Section 7: a tactic's support module may be added only if it does not import the target's module.
    Candidates are SUPPORT_MODULES and everything they import; each one is checked on its own."""
    memo = {} if memo is None else memo

    def clo(m: str) -> set[str]:
        if m not in memo:
            memo[m] = closure(imports, m)
        return memo[m]

    cands: set[str] = set()
    for s in SUPPORT_MODULES:
        if s in imports:
            cands |= clo(s) | {s}
    return sorted(c for c in cands if c != module and module not in clo(c))


def control_entries() -> list[dict[str, Any]]:
    c = json.loads((HERE / "controls.json").read_text())
    out = []
    for i, s in enumerate(c["false"]):
        out.append({"id": f"false-{i:02d}", "statement": s, "scripts": c["false_scripts"],
                    "conditions": [{"name": "N", "candidates": []}, {"name": "X", "candidates": c["lemmas"]}]})
    for i, t in enumerate(c["true"]):
        out.append({"id": f"true-{i:02d}", "statement": t["statement"], "scripts": t["refuse"] + t["accept"],
                    "conditions": [], "accept": t["accept"]})
    return out


def check_controls(lines: list[dict[str, Any]], entries: list[dict[str, Any]]) -> list[str]:
    """G1: returns the list of violations (empty = pass)."""
    bad: list[str] = []
    accept = {e["id"]: set(e.get("accept", [])) for e in entries}
    seen: set[str] = set()
    for x in lines:
        if not x.get("control") and x.get("event") != "control-script":
            continue
        t = x.get("target", "")
        seen.add(t)
        if x.get("event") == "control-script":
            ok = x["result"]["ok"]
            if ok != (x["script"] in accept.get(t, set())):
                bad.append(f"{t}: script {x['script']!r} ok={ok}")
        elif x.get("event") == "attempt":
            if x["outcome"] == "proved":
                bad.append(f"{t} {x.get('condition')}: false statement proved")
            if x["outcome"] == "setup-failure":
                bad.append(f"{t}: setup-failure {x.get('why')}")
    for e in entries:
        if e["id"] not in seen:
            bad.append(f"{e['id']}: no result")
    return bad


def cmd_controls(a: argparse.Namespace) -> None:
    corpus = json.loads(Path(a.corpus).read_text())
    entries = control_entries()
    report = {}
    for m in a.modules.split(","):
        job = {"module": m, "split": "controls", "step_heartbeats": a.heartbeats, "budget_ms": 10000,
               "max_lemmas": a.max_lemmas, "recipe": RECIPES[a.recipe],
               "support_imports": support_imports(corpus["imports"], m), "targets": [],
               "controls": entries}
        jp = Path(a.out) / f"controls.{m}.json"
        jp.parent.mkdir(parents=True, exist_ok=True)
        jp.write_text(json.dumps(job))
        r = subprocess.run(["lean", "--run", str(HERE / "Runner.lean"), "run", str(jp)], capture_output=True,
                           text=True, env=lean_env(), check=False)
        (Path(a.out) / f"controls.{m}.jsonl").write_text(r.stdout)
        lines = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        report[m] = {"exit": r.returncode, "violations": check_controls(lines, entries),
                     "results": sum(1 for x in lines if x.get("event") in ("attempt", "control-script"))}
    print(json.dumps(report, indent=1))
    if any(v["violations"] or v["exit"] for v in report.values()):
        raise SystemExit(1)


def cmd_jobs(a: argparse.Namespace) -> None:
    corpus = json.loads(Path(a.corpus).read_text())
    sel = json.loads(Path(a.selection).read_text())
    l2a = l2a_clusters(json.loads(Path(a.normal_forms).read_text()))
    th = corpus["theorems"]
    by_module: dict[str, list[str]] = defaultdict(list)
    for n, x in th.items():
        if not x["helper"]:
            by_module[x["module"]].append(n)
    helpers = {n for n, x in th.items() if x["helper"]}
    hash_to_names: dict[str, set[str]] = defaultdict(set)
    for n, x in th.items():
        hash_to_names[x["statement_hash"]].add(n)
    cache: dict[tuple[str, str], Index] = {}
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    jobs: dict[str, dict[str, Any]] = {}
    build_s = [0.0]
    t_all = time.process_time()
    for split in a.splits.split(","):
        for n in sel[split]:
            conds = conditions_for(n, corpus, l2a, a.mem_salt, a.seed, cache, by_module, helpers, hash_to_names, build_s)
            m = th[n]["module"]
            j = jobs.setdefault(f"{split}.{m}", {"module": m, "split": split, "step_heartbeats": a.heartbeats,
                                                  "budget_ms": a.budget_ms, "max_lemmas": a.max_lemmas,
                                                  "recipe": RECIPES[a.recipe], "recipe_name": a.recipe,
                                                  "support_imports": support_imports(corpus["imports"], m),
                                                  "targets": []})
            j["targets"].append({"target": n, "family": family_of(m), "split": split,
                                 "statement_hash": th[n]["statement_hash"],
                                 "conditions": conds})
    total = time.process_time() - t_all
    for k, j in jobs.items():
        (out / f"{k}.json").write_text(json.dumps(j))
    print(json.dumps({"jobs": len(jobs), "targets": sum(len(j["targets"]) for j in jobs.values()),
                      "indexes": len(cache), "cpu_s_total": round(total, 2), "cpu_s_index_build": round(build_s[0], 2)}))


def resume_state(out_path: Path, wanted: dict[str, set[str]]) -> set[str]:
    """Targets whose every condition is already recorded. Rows of partly recorded targets and a
    half-written last line are removed, so those targets run again from the start."""
    if not out_path.exists():
        return set()
    rows: list[tuple[str, dict[str, Any]]] = []
    for line in out_path.read_text().splitlines():
        try:
            rows.append((line, json.loads(line)))
        except json.JSONDecodeError:
            continue
    seen: dict[str, set[str]] = defaultdict(set)
    whole: set[str] = set()
    for _, x in rows:
        if x.get("event") == "attempt" and not x.get("control"):
            if "condition" in x:
                seen[x["target"]].add(x["condition"])
            else:
                whole.add(x["target"])
    done = {t for t, c in wanted.items() if t in whole or seen[t] >= c}
    keep = [line for line, x in rows if x.get("event") != "attempt" or x.get("control") or x["target"] in done]
    out_path.write_text("".join(k + "\n" for k in keep))
    return done


def _run_one(job_path: Path, out_path: Path, wall_limit: float) -> None:
    """Run one module job; restart after a kill, marking the stuck target's open conditions timeout."""
    job = json.loads(job_path.read_text())
    done: set[str] = set()
    if out_path.exists():
        for l in out_path.read_text().splitlines():
            x = json.loads(l)
            if x.get("event") == "attempt" and not x.get("control"):
                done.add(x["target"])
    targets = {t["target"]: t for t in job["targets"]}
    done = resume_state(out_path, {n: {c["name"] for c in t["conditions"]} for n, t in targets.items()})
    while True:
        remaining = [t for t in targets if t not in done]
        if not remaining:
            return
        job["skip"] = sorted(done)
        tmp = out_path.with_suffix(".job.json")
        tmp.write_text(json.dumps(job))
        p = subprocess.Popen(["lean", "--run", str(HERE / "Runner.lean"), "run", str(tmp)],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, env=lean_env())
        current, seen_conds, last = None, set(), time.monotonic()
        killed = False
        import selectors
        sel = selectors.DefaultSelector()
        sel.register(p.stdout, selectors.EVENT_READ)
        with out_path.open("a") as f:
            while True:
                if not sel.select(timeout=1.0):
                    if p.poll() is not None:
                        break
                    if current and time.monotonic() - last > wall_limit:
                        p.kill()
                        killed = True
                        break
                    continue
                line = p.stdout.readline()
                if not line.endswith("\n"):
                    break
                x = json.loads(line)
                if x.get("event") == "start":
                    current, seen_conds, last = x["target"], set(), time.monotonic()
                    continue
                if x.get("event") == "attempt" and not x.get("control"):
                    seen_conds.add(x.get("condition"))
                    last = time.monotonic()
                    if seen_conds >= {c["name"] for c in targets[x["target"]]["conditions"]} or "condition" not in x:
                        done.add(x["target"])
                    x["retrieval_cpu_s"] = next((c["retrieval_cpu_s"] for c in targets[x["target"]]["conditions"]
                                                 if c["name"] == x.get("condition")), 0.0)
                    line = json.dumps(x) + "\n"
                f.write(line)
                f.flush()
            p.wait()
            if killed and current in targets:
                for c in [k["name"] for k in targets[current]["conditions"]]:
                    if c not in seen_conds:
                        f.write(json.dumps({"event": "attempt", "target": current, "module": job["module"],
                                            "family": family_of(job["module"]), "split": job["split"],
                                            "condition": c, "outcome": "timeout", "why": "wall limit, worker killed",
                                            "cpu_ms": None}) + "\n")
                done.add(current)
            elif not killed:
                # process ended: anything not reported is a crash, recorded, never dropped
                for t in remaining:
                    if t not in done:
                        f.write(json.dumps({"event": "attempt", "target": t, "module": job["module"],
                                            "split": job["split"], "outcome": "setup-failure",
                                            "why": "runner exited before reporting"}) + "\n")
                        done.add(t)


def cmd_run(a: argparse.Namespace) -> None:
    jobs = sorted(Path(a.jobs).glob(f"{a.split}.*.json"))
    wall = 60.0 if a.wall is None else a.wall
    if a.split == "test":
        wall = check_frozen(jobs, Path(a.frozen).resolve() if a.frozen else HERE / "frozen.json", a.wall)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(a.workers) as ex:
        list(ex.map(lambda j: _run_one(j, out / (j.stem + ".jsonl"), wall), jobs))


# ---------------------------------------------------------------- analysis


def load_attempts(paths: Iterable[Path]) -> list[dict[str, Any]]:
    rows = []
    for p in paths:
        op = gzip.open if str(p).endswith(".gz") else open
        with op(p, "rt") as f:
            for l in f:
                x = json.loads(l)
                if x.get("event") == "attempt" and not x.get("control"):
                    rows.append(x)
    return rows


def check_complete(rows: list[dict[str, Any]], expected: set[str] | None = None) -> None:
    """Refuse result sets where conditions would be compared over different targets."""
    seen: dict[str, Counter[str]] = defaultdict(Counter)
    for x in rows:
        seen[x["target"]][x.get("condition", "*")] += 1
    bad = sorted(t for t, c in seen.items() if not (set(c) == {"*"} or set(c) == set(CONDITIONS))
                 or max(c.values()) > 1)
    if bad:
        raise SystemExit(f"incomplete or duplicated conditions for {len(bad)} targets, e.g. {bad[:3]}")
    if expected is not None and set(seen) != expected:
        raise SystemExit(f"targets differ from frozen: missing {len(expected - set(seen))}, "
                         f"extra {len(set(seen) - expected)}")


def quarter_mismatches(rows: list[dict[str, Any]]) -> dict[str, int]:
    """Targets where R's lemmas do not have the same size quarters as M's (needs `quarters` rows)."""
    r = {(x["target"], x.get("condition")): x for x in rows}
    out = {}
    for fk in FRACTIONS:
        out[fk] = sum(1 for (t, c), x in r.items()
                      if c == f"M{fk}" and "quarters" in x and "quarters" in r.get((t, f"R{fk}"), {})
                      and sorted(x["quarters"]) != sorted(r[(t, f"R{fk}")]["quarters"]))
    return out


def per_target(rows: list[dict[str, Any]], unsolved_cost: float = 20.0) -> dict[str, dict[str, tuple[int, float]]]:
    """target -> condition -> (proved 0/1, cost seconds incl. retrieval; unproved = 20 s)."""
    out: dict[str, dict[str, tuple[int, float]]] = defaultdict(dict)
    for x in rows:
        c = x.get("condition")
        if c is None:
            for cc in CONDITIONS:
                out[x["target"]][cc] = (0, unsolved_cost)
            continue
        ok = 1 if x["outcome"] == "proved" else 0
        cost = (x.get("cpu_ms") or 0) / 1000 + (x.get("retrieval_cpu_s") or 0) if ok else unsolved_cost
        out[x["target"]][c] = (ok, cost)
    return out


def bootstrap(pt: dict[str, dict[str, tuple[int, float]]], module_of: dict[str, str], a: str, b: str,
              idx: int, n: int = 10000, seed: int = 20261230) -> tuple[float, float, float]:
    """Mean over targets of (a - b), with a 95% interval from resampling whole modules."""
    by_mod: dict[str, list[float]] = defaultdict(list)
    for t, cs in pt.items():
        if a in cs and b in cs:
            by_mod[module_of[t]].append(cs[a][idx] - cs[b][idx])
    mods = sorted(by_mod)
    if not mods:
        return (math.nan, math.nan, math.nan)
    sums = [(sum(by_mod[m]), len(by_mod[m])) for m in mods]
    point = sum(s for s, _ in sums) / sum(k for _, k in sums)
    rng = random.Random(seed)
    stats = []
    for _ in range(n):
        s = k = 0
        for _ in mods:
            ss, kk = sums[rng.randrange(len(mods))]
            s += ss
            k += kk
        stats.append(s / k)
    stats.sort()
    return (point, stats[int(0.025 * n)], stats[int(0.975 * n) - 1])


def jobs_digest(job: dict[str, Any]) -> str:
    """SHA-256 of a job without the measured retrieval times."""
    j = json.loads(json.dumps(job))
    for t in j["targets"]:
        for c in t["conditions"]:
            c.pop("retrieval_cpu_s", None)
    return hashlib.sha256(json.dumps(j, sort_keys=True).encode()).hexdigest()


def file_digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


VERDICT_RULE = (
    "beat = the 95% module-bootstrap interval of the difference is wholly above zero (below zero for cost). "
    "Supported: M100-R100 proved >= 0.05 and beats; M100 cost beats N and R100; M100 beats M25 on proved. "
    "Reuse without growth: the first two, not the third. Not supported: M100 does not beat R100 on proved. "
    "Unclear: anything else."
)


def verdict(comps: dict[str, tuple[float, float, float]]) -> str:
    d, lo, _ = comps["M100-R100 proved"]
    first = d >= 0.05 and lo > 0
    cost = comps["M100-N cost"][2] < 0 and comps["M100-R100 cost"][2] < 0
    if lo <= 0:
        return "Not supported"
    if first and cost:
        return "Supported" if comps["M100-M25 proved"][1] > 0 else "Reuse without growth"
    return "Unclear"


def cmd_freeze(a: argparse.Namespace) -> None:
    corpus = json.loads(Path(a.corpus).read_text())
    sel = json.loads(Path(a.selection).read_text())
    jobs = {p.stem: json.loads(p.read_text()) for p in sorted(Path(a.jobs).glob("test.*.json"))}
    if not jobs:
        raise SystemExit("no test jobs")
    any_job = next(iter(jobs.values()))
    mem = {m: {f"{k}": memory_modules(corpus["imports"], m, f, a.mem_salt) for k, f in FRACTIONS.items()}
           for m in sorted({j["module"] for j in jobs.values()})}
    frozen = {
        "lean": "4.35.0", "commit": a.commit, "created_by": "lemma_reuse.py freeze",
        "targets": {t["target"]: t["statement_hash"] for j in jobs.values() for t in j["targets"]},
        "salts": {"split": sel["split_salt"], "pick": sel["pick_salt"], "memory": a.mem_salt, "random_seed": a.seed},
        "recipe_name": any_job["recipe_name"], "recipe": any_job["recipe"],
        "limits": {"step_heartbeats": any_job["step_heartbeats"], "budget_ms": any_job["budget_ms"],
                   "max_lemmas": any_job["max_lemmas"], "candidates": CANDIDATES, "wall_s": 60},
        "support_modules": SUPPORT_MODULES, "conditions": CONDITIONS, "verdict_rule": VERDICT_RULE,
        "code_sha256": {n: file_digest(HERE / n) for n in ("Runner.lean", "lemma_reuse.py", "controls.json")},
        "job_sha256": {k: jobs_digest(j) for k, j in jobs.items()},
        "memory_modules_sha256": hashlib.sha256(json.dumps(mem, sort_keys=True).encode()).hexdigest(),
        "memory_modules": mem,
    }
    Path(a.out).write_text(json.dumps(frozen, indent=1))
    print(json.dumps({"targets": len(frozen["targets"]), "jobs": len(jobs)}))


def check_frozen(jobs: list[Path], frozen_path: Path, wall: float | None = None) -> float:
    """G5: a test run needs a committed frozen.json that matches the code and the jobs."""
    fz = json.loads(frozen_path.read_text())
    for n, d in fz["code_sha256"].items():
        if file_digest(HERE / n) != d:
            raise SystemExit(f"G5: {n} differs from frozen.json")
    got = {p.stem: jobs_digest(json.loads(p.read_text())) for p in jobs}
    if got != fz["job_sha256"]:
        raise SystemExit("G5: jobs differ from frozen.json")
    r = subprocess.run(["git", "diff", "--quiet", "HEAD", "--", str(frozen_path)], cwd=HERE, check=False)
    t = subprocess.run(["git", "ls-files", "--error-unmatch", str(frozen_path)], cwd=HERE, check=False,
                       capture_output=True)
    if r.returncode or t.returncode:
        raise SystemExit("G5: frozen.json is not committed")
    limit = float(fz["limits"]["wall_s"])
    if wall is not None and wall != limit:
        raise SystemExit(f"G5: --wall {wall} differs from the frozen limit {limit}")
    return limit


def cmd_verify(a: argparse.Namespace) -> None:
    """Second check: each distinct (target, winning script) again, alone, in a fresh process."""
    jobs: dict[str, dict[str, Any]] = {}
    for p in Path(a.jobs).glob(f"{a.split}.*.json"):
        j = json.loads(p.read_text())
        jobs[j["module"]] = j
    wins: set[tuple[str, str, str]] = set()
    for x in load_attempts(Path(p) for p in a.attempts):
        if x["outcome"] == "proved":
            s = next(s for s in x["steps"] if s["ok"])
            wins.add((x["module"], x["target"], s["script"]))
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)

    def one(item: tuple[int, tuple[str, str, str]]) -> dict[str, Any]:
        i, (m, t, script) = item
        j = dict(jobs[m])
        j["recipe"] = {"base": [_t("v", "", script)], "per_lemma": [], "joined": []}
        j["targets"] = [{"target": t, "conditions": [{"name": "N", "candidates": []}]}]
        jp = out / f"v{i}.json"
        jp.write_text(json.dumps(j))
        r = subprocess.run(["lean", "--run", str(HERE / "Runner.lean"), "run", str(jp)], capture_output=True,
                           text=True, env=lean_env(), check=False, timeout=600)
        rows = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        ok = any(x.get("event") == "attempt" and x.get("outcome") == "proved" for x in rows)
        return {"target": t, "script": script, "confirmed": ok}

    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(a.workers) as ex:
        res = list(ex.map(one, enumerate(sorted(wins))))
    (out / "second_check.json").write_text(json.dumps(res, indent=1))
    print(json.dumps({"checked": len(res), "confirmed": sum(r["confirmed"] for r in res),
                      "not_confirmed": [r["target"] for r in res if not r["confirmed"]]}))


def single_lemma_targets(rows: list[dict[str, Any]]) -> set[str]:
    """Targets some condition solved with one lemma (a per-lemma step, label 4*)."""
    return {x["target"] for x in rows if x["outcome"] == "proved" and str(x.get("step", "")).startswith("4")}


def rates(pt: dict[str, dict[str, tuple[int, float]]]) -> dict[str, list[float]]:
    out = {}
    for c in CONDITIONS:
        v = [x[c] for x in pt.values() if c in x]
        out[c] = [sum(p for p, _ in v) / max(1, len(v)), sum(k for _, k in v) / max(1, len(v))]
    return out


def cmd_analyze(a: argparse.Namespace) -> None:
    rows = load_attempts(Path(p) for p in a.attempts)
    check_complete(rows, set(json.loads(Path(a.frozen).read_text())["targets"]) if a.frozen else None)
    pt = per_target(rows)
    module_of = {x["target"]: x["module"] for x in rows}
    rate = {c: sum(v[c][0] for v in pt.values() if c in v) / max(1, sum(c in v for v in pt.values()))
            for c in CONDITIONS}
    cost = {c: sum(v[c][1] for v in pt.values() if c in v) / max(1, sum(c in v for v in pt.values()))
            for c in CONDITIONS}
    outcomes = Counter((x.get("condition"), x["outcome"]) for x in rows)
    comps = {}
    for (aa, bb, idx) in [("M100", "R100", 0), ("M100", "N", 1), ("M100", "R100", 1), ("M100", "M25", 0),
                          ("O", "R100", 0), ("M100", "N", 0)]:
        comps[f"{aa}-{bb} {'proved' if idx == 0 else 'cost'}"] = bootstrap(pt, module_of, aa, bb, idx, a.boot)
    setup = sum(1 for x in rows if x["outcome"] == "setup-failure") / max(1, len(rows))
    fam = {x["target"]: family_of(x["module"]) for x in rows}
    by_family = {}
    for f in sorted(set(fam.values())):
        sub = {t: v for t, v in pt.items() if fam[t] == f}
        by_family[f] = {"targets": len(sub), "proved": {c: round(r[0], 3) for c, r in rates(sub).items()}}
    single = single_lemma_targets(rows)
    rest = {t: v for t, v in pt.items() if t not in single}
    lost = sorted(t for t, v in pt.items() if v.get("M100", (0,))[0] == 0 and (v.get("N", (0,))[0] or v.get("R100", (0,))[0]))
    res = {"targets": len(pt), "attempts": len(rows), "verdict": verdict(comps), "by_family": by_family,
           "single_lemma_targets": len(single),
           "without_single_lemma": {"targets": len(rest), "proved": {c: r[0] for c, r in rates(rest).items()},
                                    "M100-R100 proved": bootstrap(rest, module_of, "M100", "R100", 0, a.boot)},
           "lost_by_M100": lost, "quarter_mismatches": quarter_mismatches(rows), "proved_rate": rate, "mean_cost_s": cost,
           "comparisons": comps, "setup_failure_share": setup,
           "outcomes": {f"{k[0]}:{k[1]}": v for k, v in sorted(outcomes.items(), key=str)}}
    print(json.dumps(res, indent=1))


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="cmd", required=True)
    p = sp.add_parser("corpus"); p.add_argument("--exports", required=True); p.add_argument("--out", required=True)
    p.set_defaults(f=cmd_corpus)
    p = sp.add_parser("census"); p.add_argument("--modules", required=True); p.add_argument("--out", required=True)
    p.add_argument("--workers", type=int, default=3); p.set_defaults(f=cmd_census)
    p = sp.add_parser("select")
    for k in ("corpus", "census", "out"):
        p.add_argument(f"--{k}", required=True)
    p.add_argument("--split-salt", default="lemma-reuse-split-v1"); p.add_argument("--pick-salt", default="lemma-reuse-pick-v1")
    p.add_argument("--dev-share", type=float, default=0.25); p.add_argument("--dev", type=int, default=100)
    p.add_argument("--test", type=int, default=500); p.add_argument("--per-module", type=int, default=60)
    p.set_defaults(f=cmd_select)
    p = sp.add_parser("jobs")
    for k in ("corpus", "selection", "normal-forms", "out"):
        p.add_argument(f"--{k}", required=True)
    p.add_argument("--splits", default="dev"); p.add_argument("--mem-salt", default="lemma-reuse-memory-v1")
    p.add_argument("--seed", default="lemma-reuse-random-v1"); p.add_argument("--heartbeats", type=int, default=20000)
    p.add_argument("--budget-ms", type=int, default=10000); p.add_argument("--max-lemmas", type=int, default=8)
    p.add_argument("--recipe", default="v1", choices=sorted(RECIPES))
    p.set_defaults(f=cmd_jobs)
    p = sp.add_parser("controls"); p.add_argument("--corpus", required=True); p.add_argument("--out", required=True)
    p.add_argument("--modules", default="Init.Data.Nat.Lemmas,Init.Data.List.Perm,Std.Data.HashMap.Lemmas")
    p.add_argument("--heartbeats", type=int, default=20000); p.add_argument("--recipe", default="v1", choices=sorted(RECIPES))
    p.add_argument("--max-lemmas", type=int, default=8); p.set_defaults(f=cmd_controls)
    p = sp.add_parser("run"); p.add_argument("--jobs", required=True); p.add_argument("--out", required=True)
    p.add_argument("--split", default="dev"); p.add_argument("--workers", type=int, default=3)
    p.add_argument("--wall", type=float); p.add_argument("--frozen"); p.set_defaults(f=cmd_run)
    p = sp.add_parser("freeze")
    for k in ("corpus", "selection", "jobs", "commit", "out"):
        p.add_argument(f"--{k}", required=True)
    p.add_argument("--mem-salt", default="lemma-reuse-memory-v1"); p.add_argument("--seed", default="lemma-reuse-random-v1")
    p.set_defaults(f=cmd_freeze)
    p = sp.add_parser("verify"); p.add_argument("attempts", nargs="+")
    p.add_argument("--jobs", required=True); p.add_argument("--out", required=True); p.add_argument("--split", default="test")
    p.add_argument("--workers", type=int, default=3); p.set_defaults(f=cmd_verify)
    p = sp.add_parser("analyze"); p.add_argument("attempts", nargs="+"); p.add_argument("--frozen"); p.add_argument("--boot", type=int, default=10000)
    p.set_defaults(f=cmd_analyze)
    a = ap.parse_args(argv)
    a.f(a)


if __name__ == "__main__":
    main()
