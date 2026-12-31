"""Tests for the lemma-reuse harness: nested memories, leak rules, BM25 parity, G1 checker.

AuthorityEffect: None.
"""
from __future__ import annotations

import random

import pytest

from aleph_ir.infrastructure.retrieval_eval import _build_idf, _bm25_score
from experiments.lemma_reuse import lemma_reuse as lr


def _graph(n: int = 40, seed: int = 1) -> dict[str, list[str]]:
    rng = random.Random(seed)
    mods = [f"Init.Data.M{i:02d}" for i in range(n)]
    return {m: rng.sample(mods[:i], min(i, 3)) for i, m in enumerate(mods)}


def _corpus(imports: dict[str, list[str]]) -> dict:
    rng = random.Random(2)
    consts = [f"C{i}" for i in range(30)]
    th = {}
    for m in imports:
        for j in range(5):
            toks = rng.sample(consts, rng.randint(1, 6))
            th[f"{m}.t{j}"] = {"module": m, "helper": False, "tokens": toks, "nodes": rng.randint(5, 200),
                               "deps_value": [], "statement_hash": lr.hkey(m, str(j))}
    return {"imports": imports, "theorems": th}


def test_memories_are_nested_and_exclude_own_module() -> None:
    g = _graph()
    for m in g:
        m25 = set(lr.memory_modules(g, m, 0.25, "s"))
        m50 = set(lr.memory_modules(g, m, 0.50, "s"))
        m100 = set(lr.memory_modules(g, m, 1.0, "s"))
        assert m25 <= m50 <= m100 == lr.closure(g, m)
        assert m not in m100


def test_closure_only_reaches_earlier_modules() -> None:
    g = _graph()
    order = list(g)
    for m in g:
        assert all(order.index(x) < order.index(m) for x in lr.closure(g, m))


def test_fast_bm25_equals_retrieval_eval() -> None:
    c = _corpus(_graph())
    by_module: dict[str, list[str]] = {}
    for n, x in c["theorems"].items():
        by_module.setdefault(x["module"], []).append(n)
    mods = sorted(by_module)
    idx = lr.Index(c["theorems"], mods, by_module)
    docs = [{"t": c["theorems"][n]["tokens"]} for n in idx.names]
    idf = _build_idf(docs, "t")
    avgdl = sum(len(d["t"]) for d in docs) / len(docs)
    q = ["C1", "C2", "C1", "C7"]
    for n in idx.names[:50]:
        assert idx.score(q, n) == pytest.approx(_bm25_score(q, c["theorems"][n]["tokens"], idf, avgdl), abs=0)


def _setup(target_tokens: list[str]) -> tuple[dict, str]:
    g = _graph()
    c = _corpus(g)
    t = "Init.Data.M39.t0"
    c["theorems"][t]["tokens"] = target_tokens
    return c, t


def _conds(c: dict, t: str, l2a: dict[str, int]) -> dict[str, list[str]]:
    th = c["theorems"]
    by_module: dict[str, list[str]] = {}
    for n, x in th.items():
        if not x["helper"]:
            by_module.setdefault(x["module"], []).append(n)
    helpers = {n for n, x in th.items() if x["helper"]}
    h2n: dict[str, set[str]] = {}
    for n, x in th.items():
        h2n.setdefault(x["statement_hash"], set()).add(n)
    conds = lr.conditions_for(t, c, l2a, "salt", "seed", {}, by_module, helpers, h2n, [0.0])
    return {x["name"]: x["candidates"] for x in conds}


def test_leak_rules_remove_twins_helpers_and_same_l2a() -> None:
    c, t = _setup(["C1", "C2", "C3"])
    th = c["theorems"]
    mem = sorted(lr.closure(c["imports"], "Init.Data.M39"))
    twin_hash, twin_l2a, helper = f"{mem[0]}.t0", f"{mem[0]}.t1", f"{mem[0]}.t2"
    for n in (twin_hash, twin_l2a, helper):
        th[n]["tokens"] = ["C1", "C2", "C3"]
    th[twin_hash]["statement_hash"] = th[t]["statement_hash"]
    th[helper]["helper"] = True
    conds = _conds(c, t, {t: 7, twin_l2a: 7})
    for name, cands in conds.items():
        for banned in (t, twin_hash, twin_l2a, helper):
            assert banned not in cands, (name, banned)
    assert conds["N"] == []


def test_query_uses_statement_only() -> None:
    c, t = _setup(["C1", "C4"])
    before = _conds(c, t, {})
    c["theorems"][t]["deps_value"] = ["anything"]
    c2 = dict(c)
    th2 = dict(c["theorems"])
    th2["Init.Data.M39.renamed"] = th2.pop(t)
    c2["theorems"] = th2
    after = _conds(c2, "Init.Data.M39.renamed", {})
    for k in ("M25", "M50", "M100"):
        assert before[k] == after[k]
    # R draws use the target name only as a random seed, never as a query


def test_random_matches_retrieved_size_quarters_and_is_seeded() -> None:
    c, t = _setup(["C1", "C2", "C5", "C9"])
    a = _conds(c, t, {})
    b = _conds(c, t, {})
    assert a == b
    th = c["theorems"]
    by_module: dict[str, list[str]] = {}
    for n, x in th.items():
        by_module.setdefault(x["module"], []).append(n)
    idx = lr.Index(th, lr.memory_modules(c["imports"], "Init.Data.M39", 1.0, "salt"), by_module)
    qm = sorted(idx.quarter(n) for n in a["M100"])
    qr = sorted(idx.quarter(n) for n in a["R100"])
    assert qm == qr


def test_memory_lemmas_come_from_the_right_fraction() -> None:
    c, t = _setup(["C1", "C2", "C3", "C4"])
    a = _conds(c, t, {})
    for fk, f in lr.FRACTIONS.items():
        mods = set(lr.memory_modules(c["imports"], "Init.Data.M39", f, "salt"))
        for n in a[f"M{fk}"] + a[f"R{fk}"]:
            assert c["theorems"][n]["module"] in mods


def test_l2a_listing_must_be_complete() -> None:
    ok = {"l2a_clusters_total": 1, "l2a_clusters": [{"members": [{"name": "a"}, {"name": "b"}]}]}
    assert lr.l2a_clusters(ok) == {"a": 0, "b": 0}
    with pytest.raises(SystemExit):
        lr.l2a_clusters({"l2a_clusters_total": 2, "l2a_clusters": ok["l2a_clusters"]})


def test_g1_checker_flags_a_proved_false_statement() -> None:
    entries = [{"id": "false-00", "accept": []}, {"id": "true-00", "accept": ["decide"]}]
    good = [{"event": "attempt", "control": True, "target": "false-00", "condition": "N", "outcome": "failed"},
            {"event": "control-script", "target": "true-00", "script": "decide", "result": {"ok": True}},
            {"event": "control-script", "target": "true-00", "script": "sorry", "result": {"ok": False}}]
    assert lr.check_controls(good, entries) == []
    bad = good + [{"event": "attempt", "control": True, "target": "false-00", "condition": "X", "outcome": "proved"},
                  {"event": "control-script", "target": "true-00", "script": "sorry", "result": {"ok": True}}]
    assert len(lr.check_controls(bad, entries)) == 2
    assert lr.check_controls(good[:1], entries) == ["true-00: no result"]


def test_helper_names() -> None:
    assert lr.is_helper("List.foo._simp_1", False)
    assert lr.is_helper("Nat.add.eq_1", False)
    assert lr.is_helper("Nat.add_comm", True)
    assert not lr.is_helper("Nat.eq_of_le_of_lt", False)


def test_support_imports_never_import_the_target_module() -> None:
    g = {"Init.A": [], "Init.T": ["Init.A"], "Init.B": ["Init.T"], "Init.C": ["Init.A"],
         "Init.Grind": ["Init.B", "Init.C"], "Init.Omega": ["Init.A"]}
    assert lr.support_imports(g, "Init.T") == ["Init.A", "Init.C", "Init.Omega"]


def test_verdict_rule() -> None:
    base = {"M100-R100 proved": (0.1, 0.05, 0.15), "M100-N cost": (-1.0, -2.0, -0.5),
            "M100-R100 cost": (-1.0, -2.0, -0.5), "M100-M25 proved": (0.1, 0.02, 0.2)}
    assert lr.verdict(base) == "Supported"
    assert lr.verdict({**base, "M100-M25 proved": (0.0, -0.1, 0.1)}) == "Reuse without growth"
    assert lr.verdict({**base, "M100-R100 proved": (0.02, 0.0, 0.04)}) == "Not supported"
    assert lr.verdict({**base, "M100-R100 proved": (0.03, 0.01, 0.05)}) == "Unclear"
