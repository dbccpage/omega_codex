"""Stage `validate`: leak-controlled splits, frozen eval list, length and label checks.

Group = union-find over family (first three module-name parts), statement address, and
any verified AlephIR relationship supplied (`relationships`, aleph-ir acquire output).
Split = SHA-256(salt, group root) mod 100: <80 train, <90 validation, else test.
Families reserved by another experiment (`reserved_families`) never enter train.
Revoked pair ids are removed before splitting. Over-length inputs are excluded, never
truncated. Labels are ordered by training frequency (most frequent first) and capped at
`max_labels`; the cap is counted, not silent. Semantic non-leakage is NOT established.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path
from typing import Any

from .manifest import GzJsonlWriter, StageRefused, StageResult, read_jsonl, sha256_file, write_json


class DSU:
    def __init__(self) -> None:
        self.p: dict[str, str] = {}

    def find(self, x: str) -> str:
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a: str, b: str) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            if rb < ra:
                ra, rb = rb, ra
            self.p[rb] = ra


def bucket(salt: str, root: str) -> int:
    return int(hashlib.sha256(f"split/v1\0{salt}\0{root}".encode()).hexdigest(), 16) % 100


def stage(work: Path, cfg: dict[str, Any], pairs_path: Path, extra: dict[str, Path]):
    def fn(out: Path) -> StageResult:
        revoked = set()
        if "revocations" in extra:
            revoked = {l.strip() for l in extra["revocations"].read_text().splitlines() if l.strip()}
        reserved = set(cfg.get("reserved_families", []))
        rows, dsu = [], DSU()
        n_revoked = 0
        for r in read_jsonl(pairs_path):
            if r["id"] in revoked:
                n_revoked += 1
                continue
            rows.append(r)
            dsu.union("fam:" + r["family"], "stmt:" + r["stmt"])
            dsu.union("fam:" + r["family"], "id:" + r["id"])
        rel_used = 0
        if "relationships" in extra:
            names = {r["name"]: r["id"] for r in rows}
            for rel in read_jsonl(extra["relationships"]):
                if rel.get("state") != "VERIFIED_RELATIONSHIP":
                    continue
                a, b = rel.get("left") or rel.get("representative"), rel.get("right") or rel.get("member")
                if a in names and b in names:
                    dsu.union("id:" + names[a], "id:" + names[b])
                    rel_used += 1
        salt = cfg["split_salt"]
        max_in, max_lab = cfg["max_input_tokens"], cfg["max_labels"]
        split_of: dict[str, str] = {}
        excl: Counter[str] = Counter()
        kept = []
        for r in rows:
            if len(r["input"]) > max_in:
                excl["over-length"] += 1
                continue
            b = bucket(salt, dsu.find("id:" + r["id"]))
            s = "train" if b < 80 else ("validation" if b < 90 else "test")
            if s == "train" and r["family"] in reserved:
                s = "reserved"
            split_of[r["id"]] = s
            kept.append(r)
        # leak checks: no group root and no statement address in two splits
        root_split: dict[str, set[str]] = {}
        stmt_split: dict[str, set[str]] = {}
        for r in kept:
            root_split.setdefault(dsu.find("id:" + r["id"]), set()).add(split_of[r["id"]])
            stmt_split.setdefault(r["stmt"], set()).add(split_of[r["id"]])
        cross_groups = sum(1 for v in root_split.values() if len(v - {"reserved"}) > 1)
        cross_stmt = sum(1 for v in stmt_split.values() if len(v - {"reserved"}) > 1)
        if cross_groups or cross_stmt:
            raise StageRefused("split-leak", f"groups {cross_groups}, statements {cross_stmt}")
        freq: Counter[str] = Counter()
        for r in kept:
            if split_of[r["id"]] == "train":
                freq.update(r["labels"])
        capped = 0
        w = GzJsonlWriter(out / "dataset.jsonl.gz")
        counts: Counter[str] = Counter()
        for r in sorted(kept, key=lambda x: x["id"]):
            labs = sorted(r["labels"], key=lambda l: (-freq.get(l, 0), l))
            if len(labs) > max_lab:
                capped += 1
            w.write({"id": r["id"], "module": r["module"], "name": r["name"], "family": r["family"],
                     "stmt": r["stmt"], "split": split_of[r["id"]], "input": r["input"],
                     "labels_all": r["labels"], "labels": labs[:max_lab], "usable": r.get("usable", True)})
            counts[split_of[r["id"]]] += 1
        w.close()
        evals = sorted(r["id"] for r in kept if split_of[r["id"]] == "test" and r.get("usable", True))
        write_json(out / "eval_targets.json", {"salt": salt, "targets": evals})
        lens = sorted(len(r["input"]) for r in kept)
        q = lambda f: lens[min(len(lens) - 1, int(f * len(lens)))] if lens else 0
        smoke = cfg.get("thresholds", {"smoke": [200, 50], "preliminary": [5000, 300]})
        level = "below-smoke"
        for name in ("smoke", "preliminary"):
            if counts["train"] >= smoke[name][0] and counts["test"] >= smoke[name][1]:
                level = name
        facts = {"splits": dict(counts), "revoked": n_revoked, "excluded": dict(excl),
                 "labels_capped": capped, "relationships_used": rel_used,
                 "cross_split_groups": cross_groups, "cross_split_statements": cross_stmt,
                 "eval_targets": len(evals), "test_rows_not_lean_usable": counts["test"] - len(evals),
                 "input_tokens": {"p50": q(0.5), "p90": q(0.9), "p99": q(0.99), "max": lens[-1] if lens else 0},
                 "groups": len(root_split), "data_level": level,
                 "eval_targets_sha256": None}
        facts["eval_targets_sha256"] = sha256_file(out / "eval_targets.json")
        if level == "below-smoke":
            raise StageRefused("below-smoke-threshold", json.dumps(facts["splits"]))
        return StageResult({"dataset": out / "dataset.jsonl.gz", "eval_targets": out / "eval_targets.json"}, facts)
    return fn
