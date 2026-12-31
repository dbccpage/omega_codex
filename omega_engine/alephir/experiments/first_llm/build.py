"""Stage `build`: one lemma-suggestion pair per usable theorem in the target modules.

Label = `deps_value` names that are non-internal theorems exported from another module
of the corpus. Those lemmas are what the stored proof happens to use: not minimal, not
unique, not complete. Every exclusion is written with its reason.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path
from typing import Any

from .extract import is_target
from .manifest import GzJsonlWriter, StageRefused, StageResult, canonical_json, read_jsonl, write_json
from .serialize import tokens

PAIR_SCHEMA = "first-llm.premise-pair/v1"
GENERATED_PARTS = ("_simp_", "match_", "proof_", "_private", "_aux", "_cstage", "_spec", "_unfold",
                   "eq_def", "_sunfold", "_eq_", "congr_simp", "_proof_", "_lemma", "_hyg")


def generated(name: str) -> bool:
    parts = name.split(".")
    if any(p.startswith("_") for p in parts):
        return True
    last = parts[-1]
    return any(g in name for g in GENERATED_PARTS) or (last.startswith("eq_") and last[3:].isdigit())


def stmt_key(rec: dict[str, Any]) -> str:
    return "stmt-sha256/v1:" + hashlib.sha256(
        canonical_json([rec.get("level_params"), rec.get("type_tree")]).encode()).hexdigest()


def stage(work: Path, cfg: dict[str, Any], corpus_path: Path):
    def fn(out: Path) -> StageResult:
        corpus = json.loads(corpus_path.read_text())
        shard_dir = Path(corpus["shard_dir"])
        prefixes = cfg["target_prefixes"]
        # pass 1: index every exported theorem (name -> module, statement size)
        thm: dict[str, dict[str, Any]] = {}
        home: dict[str, str] = {}  # every exported declaration -> module
        for m in corpus["modules"]:
            p = shard_dir / f"{m}.jsonl"
            if not p.exists():
                continue
            for r in read_jsonl(p):
                home[r["name"]] = m
                if r.get("kind") == "theorem" and not r.get("is_private_name") and not generated(r["name"]):
                    toks = tokens(r["type_tree"])
                    thm[r["name"]] = {"module": m, "len": len(toks),
                                      "consts": sorted({t[2:] for t in toks if t.startswith("c:")}),
                                      "stmt": stmt_key(r)}
        write_json(out / "theorems.json", thm)
        # pass 2: pairs for target modules
        pairs = GzJsonlWriter(out / "pairs.jsonl.gz")
        excl = GzJsonlWriter(out / "exclusions.jsonl.gz")
        reasons: Counter[str] = Counter()
        dropped_label_kinds: Counter[str] = Counter()
        # families reserved for another experiment: never a target, and no statement of theirs elsewhere either
        reserved = set(json.loads(Path(cfg["reserved_families_file"]).read_text())) if cfg.get("reserved_families_file") else set()
        fam = lambda m: ".".join(m.split(".")[:3])
        reserved_stmts = {t["stmt"] for t in thm.values() if fam(t["module"]) in reserved}
        for m in corpus["targets"]:
            if fam(m) in reserved:
                reasons["reserved-family-module"] += 1
                continue
            p = shard_dir / f"{m}.jsonl"
            if not p.exists():
                reasons["module-not-exported"] += 1
                excl.write({"module": m, "reason": "module-not-exported"})
                continue
            for r in read_jsonl(p):
                if r.get("kind") != "theorem":
                    continue
                name = r["name"]
                why = None
                if r.get("is_private_name"):
                    why = "private"
                elif generated(name):
                    why = "generated-name"
                elif r.get("deps_value_status") != "complete":
                    why = f"deps-value-{r.get('deps_value_status')}"
                if why is None and stmt_key(r) in reserved_stmts:
                    why = "statement-in-reserved-family"
                if why is None:
                    labels, drop = [], Counter()
                    for d in r.get("deps_value") or []:
                        t = thm.get(d)
                        if t is None:
                            drop["not-a-corpus-theorem"] += 1
                        elif t["module"] == m:
                            drop["same-module"] += 1
                        else:
                            labels.append(d)
                    dropped_label_kinds.update(drop)
                    if not labels:
                        why = "empty-label"
                if why is not None:
                    reasons[why] += 1
                    excl.write({"module": m, "name": name, "reason": why})
                    continue
                toks = tokens(r["type_tree"])
                if "c:" + name in toks:
                    raise StageRefused("target-name-in-input", name)
                # usable: the statement needs nothing from the target's own module, so it can be
                # elaborated with only that module's imports (the leak-free Lean setup)
                usable = all(home.get(t[2:]) != m for t in toks if t.startswith("c:"))
                pairs.write({"usable": usable, "schema": PAIR_SCHEMA, "id": f"{m}::{name}", "module": m, "name": name,
                             "family": fam(m), "stmt": stmt_key(r),
                             "input": toks, "labels": sorted(set(labels)),
                             "label_dropped": dict(sorted(drop.items()))})
                reasons["admitted"] += 1
        pairs.close()
        excl.close()
        if pairs.count == 0:
            raise StageRefused("no-pairs", json.dumps(dict(reasons)))
        facts = {"pairs": pairs.count, "theorems_indexed": len(thm), "reasons": dict(reasons),
                 "label_drops": dict(dropped_label_kinds)}
        return StageResult({"pairs": out / "pairs.jsonl.gz", "exclusions": out / "exclusions.jsonl.gz",
                            "theorems": out / "theorems.json"}, facts)
    return fn
