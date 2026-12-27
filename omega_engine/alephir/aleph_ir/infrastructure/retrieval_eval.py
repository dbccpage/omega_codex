"""Comparative mathematical retrieval harness (RET00–RET04) & mechanism experiment.

AuthorityEffect: None.

Compares five bounded retrieval strategies over an Aleph IR SQLite database:
- RET00: declaration-name token/substring search (control).
- RET01: lexical BM25-style search over name + module + constant names in type_tree.
- RET02: exact expression/type key lookup (exact_key / type_key).
- RET03: skeleton_key + head_constant + constant-set Jaccard over type_tree.
- RET04: candidate typed mathematical mechanism matching (syntactic/structural
  signatures built from logical shape features in type_tree: quantifier structure,
  equality/disequality, collision/obstruction, factorization/descent, residual/
  reconstruction, idempotence, transition/future stability, diagonal/self-app).

All outputs are syntactic/experimental leads only. Provisional retrieval metrics
must be reported separately from human-adjudicated ground truth.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sqlite3
from collections import Counter
from pathlib import Path
from typing import Any

from ..domain import detect, generalize, ir

_WORD_RE = re.compile(r"[A-Za-z0-9]+")


def _split_ident_tokens(text: str) -> list[str]:
    spaced = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", text)
    return [t.lower() for t in _WORD_RE.findall(spaced) if len(t) >= 2]


def _const_names(tree: Any) -> list[str]:
    out: list[str] = []
    stack = [tree]
    while stack:
        node = stack.pop()
        if not isinstance(node, list) or not node:
            continue
        tag = node[0]
        if tag == "c" and len(node) >= 2:
            out.append(ir._name_str(node[1]))
        elif tag == "@":
            if len(node) >= 3:
                stack.append(node[1])
                stack.append(node[2])
        elif tag in ("lam", "pi") and len(node) >= 4:
            stack.append(node[2])
            stack.append(node[3])
        elif tag == "let" and len(node) >= 5:
            stack.append(node[2])
            stack.append(node[3])
            stack.append(node[4])
        elif tag == "proj" and len(node) >= 4:
            out.append(ir._name_str(node[1]))
            stack.append(node[3])
    return out


def _tag_counts(tree: Any) -> Counter[str]:
    counts: Counter[str] = Counter()
    stack = [tree]
    while stack:
        node = stack.pop()
        if not isinstance(node, list) or not node:
            continue
        tag = str(node[0])
        counts[tag] += 1
        if tag == "@" and len(node) >= 3:
            stack.append(node[1])
            stack.append(node[2])
        elif tag in ("lam", "pi") and len(node) >= 4:
            stack.append(node[2])
            stack.append(node[3])
        elif tag == "let" and len(node) >= 5:
            stack.append(node[2])
            stack.append(node[3])
            stack.append(node[4])
        elif tag == "proj" and len(node) >= 4:
            stack.append(node[3])
    return counts


def _mechanism_features(name: str, kind: str, type_tree: Any, body_tree: Any) -> set[str]:
    """Extract coarse typed/structural mechanism features from a declaration."""
    feats: set[str] = set()
    consts = _const_names(type_tree)
    const_leaves = {c.rsplit(".", 1)[-1] for c in consts if c}
    const_lower = {c.lower() for c in const_leaves}
    tags = _tag_counts(type_tree)

    has_eq = "Eq" in const_leaves or "HEq" in const_leaves
    has_ne = "Ne" in const_leaves or "Not" in const_leaves
    has_exists = "Exists" in const_leaves
    has_iff = "Iff" in const_leaves
    has_and = "And" in const_leaves
    has_or = "Or" in const_leaves
    has_pi = tags["pi"] >= 1
    has_multi_pi = tags["pi"] >= 2

    if has_eq and has_ne and (has_and or has_pi):
        feats.add("collision_or_separation")
    if has_exists and has_eq:
        feats.add("witness_exists_eq")
    if has_pi and has_eq and not has_ne:
        feats.add("equational_preservation")
    if has_iff:
        feats.add("iff_characterization")
    if has_or and has_ne:
        feats.add("refusal_or_dichotomy")
    if has_multi_pi and has_ne:
        feats.add("obstruction_blocks")

    # Domain-mechanism vocabulary carried inside *type constants* (not decl name)
    if const_lower & {"factors", "factor", "descends", "descent", "decode", "decoder", "realizedreportfiber", "fiber"}:
        feats.add("factorization_fiber")
    if const_lower & {"criteriono", "relwitness", "cert", "witnesseddistinction", "obstruct", "obstruction"}:
        feats.add("projection_obstruction")
    if const_lower & {"refines", "refine", "adequate", "joint", "least", "partition", "ker", "kernel"}:
        feats.add("refinement_adequacy")
    if const_lower & {"retainsat", "preserves", "judgedrecovery", "exactrecovery", "criterion"}:
        feats.add("criterion_retention")
    if const_lower & {"residual", "rem", "mod", "ratio", "rebuilt", "roundtrip"}:
        feats.add("residual_accounting")
    if const_lower & {"futureeq", "horizoneq", "refinereport", "futuretable", "runword", "wordcost", "stable", "faithful"}:
        feats.add("future_continuation")
    if const_lower & {"fixedpoint", "diag", "diagonal", "lawvere", "cantor", "self"}:
        feats.add("diagonal_fixed_point")
    if const_lower & {"forget", "collapse", "lossy", "nodecoder", "budget"}:
        feats.add("safe_forgetting")

    # Reuse detect.py law role classifiers when available
    try:
        rec = detect.Record(
            file="", name=name, kind=kind, universe_count=0,
            type_tree=type_tree, body=body_tree,
        )
        for law in detect.detect_laws([rec]):
            law_kind = getattr(law, "kind", None) or (law.get("kind") if isinstance(law, dict) else None)
            if law_kind:
                feats.add(f"law:{law_kind}")
    except Exception:
        pass
    return feats


_CONCEPT_MECHANISMS: dict[str, set[str]] = {
    "witnessed_distinction": {"collision_or_separation", "witness_exists_eq", "projection_obstruction", "obstruction_blocks"},
    "projection_obstruction": {"projection_obstruction", "collision_or_separation", "obstruction_blocks", "factorization_fiber"},
    "least_adequate_refinement": {"refinement_adequacy", "iff_characterization", "equational_preservation"},
    "realized_fiber_decoding": {"factorization_fiber", "iff_characterization", "equational_preservation"},
    "criterion_retention": {"criterion_retention", "iff_characterization", "equational_preservation", "law:readout_preservation"},
    "future_equivalence": {"future_continuation", "iff_characterization", "equational_preservation"},
    "separating_continuations": {"future_continuation", "collision_or_separation", "obstruction_blocks", "refusal_or_dichotomy"},
    "lawvere_diagonal_obstruction": {"diagonal_fixed_point", "obstruction_blocks", "collision_or_separation"},
    "typed_residuals": {"residual_accounting", "iff_characterization", "equational_preservation", "law:reconstruction"},
    "safe_forgetting": {"safe_forgetting", "factorization_fiber", "obstruction_blocks", "future_continuation"},
}


def _load_corpus(db_path: Path) -> list[dict[str, Any]]:
    conn = sqlite3.connect(db_path)
    try:
        rows = conn.execute(
            "SELECT id, module, name, kind, universe_count, exact_key, type_key, "
            "skeleton_key, head_constant, record_json FROM declaration "
            "WHERE stale=0 AND superseded_by IS NULL ORDER BY id ASC"
        ).fetchall()
    finally:
        conn.close()
    docs: list[dict[str, Any]] = []
    for row in rows:
        rec = json.loads(row[9])
        tt = rec.get("type_tree")
        bt = rec.get("body_tree")
        consts = _const_names(tt)
        name_tokens = _split_ident_tokens(row[2])
        lex_tokens = name_tokens + _split_ident_tokens(row[1])
        for c in consts:
            lex_tokens.extend(_split_ident_tokens(c))
        docs.append({
            "id": row[0],
            "module": row[1],
            "name": row[2],
            "kind": row[3],
            "universe_count": row[4],
            "exact_key": row[5],
            "type_key": row[6],
            "skeleton_key": row[7],
            "head_constant": row[8] or "",
            "type_tree": tt,
            "body_tree": bt,
            "const_set": {c.rsplit(".", 1)[-1] for c in consts if c},
            "name_tokens": name_tokens,
            "lex_tokens": lex_tokens,
            "mechanisms": _mechanism_features(row[2], row[3], tt, bt),
        })
    return docs


def _build_idf(docs: list[dict[str, Any]], field: str) -> dict[str, float]:
    n = max(1, len(docs))
    df: Counter[str] = Counter()
    for d in docs:
        for tok in set(d[field]):
            df[tok] += 1
    return {t: math.log((n + 1) / (c + 1)) + 1.0 for t, c in df.items()}


def _bm25_score(query_tokens: list[str], doc_tokens: list[str], idf: dict[str, float], avgdl: float) -> float:
    if not doc_tokens or not query_tokens:
        return 0.0
    tf = Counter(doc_tokens)
    k1, b = 1.5, 0.75
    dl = len(doc_tokens)
    score = 0.0
    for q in query_tokens:
        if q not in tf:
            continue
        f = tf[q]
        denom = f + k1 * (1.0 - b + b * dl / max(1.0, avgdl))
        score += idf.get(q, 0.0) * (f * (k1 + 1.0)) / denom
    return score


def _rank_strategies(docs: list[dict[str, Any]], query: dict[str, Any], top_k: int = 10) -> dict[str, list[str]]:
    idf_lex = _build_idf(docs, "lex_tokens")
    avgdl_lex = sum(len(d["lex_tokens"]) for d in docs) / max(1, len(docs))
    q_tokens = _split_ident_tokens(query["query"])
    q_set = set(q_tokens)
    concept = query.get("concept", "")
    seed_names = set(query.get("seed_declarations") or query.get("relevant_declarations") or [])
    seed_docs = [d for d in docs if d["name"] in seed_names]
    seed_type_keys = {d["type_key"] for d in seed_docs}
    seed_exact_keys = {d["exact_key"] for d in seed_docs}
    seed_skel_keys = {d["skeleton_key"] for d in seed_docs}
    seed_heads = {d["head_constant"] for d in seed_docs if d["head_constant"]}
    seed_consts = set().union(*(d["const_set"] for d in seed_docs)) if seed_docs else set()
    target_mechs = _CONCEPT_MECHANISMS.get(concept, set())

    def top(scored: list[tuple[float, str]]) -> list[str]:
        scored.sort(key=lambda x: (-x[0], x[1]))
        seen: set[str] = set()
        out: list[str] = []
        for s, name in scored:
            if s <= 0.0:
                break
            if name in seen:
                continue
            seen.add(name)
            out.append(name)
            if len(out) >= top_k:
                break
        return out

    # RET00: declaration-name token/substring overlap only
    ret00 = []
    for d in docs:
        nt = set(d["name_tokens"])
        overlap = len(q_set & nt)
        substr = 0.5 if any(q in d["name"].lower() for q in q_set) else 0.0
        ret00.append((overlap + substr, d["name"]))

    # RET01: lexical BM25 over name + module + type constants
    ret01 = [(_bm25_score(q_tokens, d["lex_tokens"], idf_lex, avgdl_lex), d["name"]) for d in docs]

    # RET02: exact key / type key match (using explicit seed only when supplied)
    ret02 = []
    for d in docs:
        if d["exact_key"] in seed_exact_keys:
            ret02.append((2.0, d["name"]))
        elif d["type_key"] in seed_type_keys:
            ret02.append((1.0, d["name"]))
        else:
            ret02.append((0.0, d["name"]))

    # RET03: skeleton + head constant + type-constant Jaccard
    ret03 = []
    for d in docs:
        s = 0.0
        if d["skeleton_key"] in seed_skel_keys:
            s += 2.0
        if d["head_constant"] and d["head_constant"] in seed_heads:
            s += 0.5
        if seed_consts and d["const_set"]:
            inter = len(seed_consts & d["const_set"])
            union = len(seed_consts | d["const_set"])
            s += inter / max(1, union)
        ret03.append((s, d["name"]))

    # RET04: typed mathematical mechanism signature + light lexical tie-break
    ret04 = []
    # RET05: hybrid BM25 (RET01) + mechanism boost (RET04)
    ret05 = []
    for d in docs:
        bm25 = _bm25_score(q_tokens, d["lex_tokens"], idf_lex, avgdl_lex)
        mech_overlap = len(target_mechs & d["mechanisms"])
        lex_tie = 0.05 * bm25
        score4 = (float(mech_overlap) + lex_tie) if mech_overlap > 0 else 0.0
        ret04.append((score4, d["name"]))
        score5 = bm25 + (1.25 * float(mech_overlap) if mech_overlap > 0 else 0.0)
        ret05.append((score5, d["name"]))

    return {
        "RET00_name": top(ret00),
        "RET01_lexical_bm25": top(ret01),
        "RET02_exact_keys": top(ret02),
        "RET03_skeleton_const": top(ret03),
        "RET04_mechanism": top(ret04),
        "RET05_hybrid": top(ret05),
    }


def _metrics(ranked: list[str], relevant: set[str], misleading: set[str]) -> dict[str, float]:
    if not relevant:
        return {"p@10": 0.0, "r@10": 0.0, "hits@10": 0.0, "mrr": 0.0, "misleading@10": 0.0}
    top10 = ranked[:10]
    hit_ranks = [i + 1 for i, name in enumerate(top10) if name in relevant]
    unique_hits = {name for name in top10 if name in relevant}
    unique_bad = {name for name in top10 if name in misleading}
    return {
        "p@10": round(len(unique_hits) / 10.0, 4),
        "r@10": round(len(unique_hits) / len(relevant), 4),
        "hits@10": 1.0 if hit_ranks else 0.0,
        "mrr": round(1.0 / hit_ranks[0], 4) if hit_ranks else 0.0,
        "misleading@10": float(len(unique_bad)),
    }


def run_eval(db_path: Path, query_path: Path) -> dict[str, Any]:
    docs = _load_corpus(db_path)
    queries = [json.loads(l) for l in query_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    adjudicated_scope = [q for q in queries if q.get("relevant_declarations")]

    per_strategy: dict[str, list[dict[str, float]]] = {
        k: [] for k in (
            "RET00_name", "RET01_lexical_bm25", "RET02_exact_keys",
            "RET03_skeleton_const", "RET04_mechanism", "RET05_hybrid",
        )
    }
    per_query: list[dict[str, Any]] = []
    for q in adjudicated_scope:
        rel = set(q["relevant_declarations"])
        bad = set(q.get("misleading_alternatives") or [])
        seeds = list(q.get("seed_declarations") or [])
        ranks_zero = _rank_strategies(docs, {**q, "seed_declarations": seeds})
        # Also evaluate RET02/RET03 using the first relevant declaration as a
        # single query seed against the *other* relevant declarations (leave-one-out).
        loo_rel = set(q["relevant_declarations"][1:]) if len(q["relevant_declarations"]) >= 2 else rel
        if not seeds and q["relevant_declarations"]:
            ranks_seed = _rank_strategies(docs, {**q, "seed_declarations": [q["relevant_declarations"][0]]})
            ranks_zero["RET02_exact_keys"] = [n for n in ranks_seed["RET02_exact_keys"] if n != q["relevant_declarations"][0]]
            ranks_zero["RET03_skeleton_const"] = [n for n in ranks_seed["RET03_skeleton_const"] if n != q["relevant_declarations"][0]]
        q_row: dict[str, Any] = {
            "id": q["id"],
            "concept": q["concept"],
            "category": q.get("query_category", ""),
            "adjudication_status": q.get("adjudication_status", "provisional"),
            "results": {},
        }
        for strat, hit_list in ranks_zero.items():
            target_rel = loo_rel if (strat in ("RET02_exact_keys", "RET03_skeleton_const") and not seeds and len(rel) >= 2) else rel
            m = _metrics(hit_list, target_rel, bad)
            per_strategy[strat].append(m)
            q_row["results"][strat] = {"metrics": m, "top3": hit_list[:3]}
        per_query.append(q_row)

    summary = {}
    for strat, rows in per_strategy.items():
        n = max(1, len(rows))
        summary[strat] = {
            "queries": len(rows),
            "mean_p@10": round(sum(r["p@10"] for r in rows) / n, 4),
            "mean_r@10": round(sum(r["r@10"] for r in rows) / n, 4),
            "hits@10_rate": round(sum(r["hits@10"] for r in rows) / n, 4),
            "mrr": round(sum(r["mrr"] for r in rows) / n, 4),
            "mean_misleading@10": round(sum(r["misleading@10"] for r in rows) / n, 4),
        }

    return {
        "corpus_db": str(db_path),
        "declarations_indexed": len(docs),
        "queries_total": len(queries),
        "queries_scored_provisional": len(adjudicated_scope),
        "note": (
            "PROVISIONAL metrics only (pending human adjudication by Jeremy & ChatGPT). "
            "RET00/RET01/RET04 are zero-seed query strategies. RET02/RET03 are evaluated as "
            "leave-one-out single-seed structural expansion (first relevant declaration as seed "
            "against the remaining relevant declarations, seed excluded from ranked output)."
        ),
        "summary": summary,
        "per_query": per_query,
    }


def run_mechanism_experiment(db_path: Path) -> dict[str, Any]:
    """Compare name similarity, exact type_key, skeleton_key, anti-unification,
    and mechanism features on projection-obstruction declarations across modules.
    """
    docs = _load_corpus(db_path)
    by_name = {d["name"]: d for d in docs}
    candidates = [
        "Aleph.Obstruction.criterionO_blocks_factors",
        "Aleph.Obstruction.relWitness_blocks_decoder",
        "Aleph.Obstruction.O_iff_equality_criterion",
        "Aleph.Obstruction.empty_source_no_pair",
        "Aleph.Obstruction.directed_not_obstruction_relation",
        "Aleph.DistinctionTransports.no_decoder_aleph_collision",
        "Aleph.Discovery.FiberWidth.factors_iff_refines",
        "Aleph.Arithmetic.Ratio.division_obstruction",
    ]
    present = [by_name[n] for n in candidates if n in by_name]
    pairs = []
    for i in range(len(present)):
        for j in range(i + 1, len(present)):
            a, b = present[i], present[j]
            au_status = "not_run"
            au_holes = None
            try:
                au = generalize.anti_unify(a["type_tree"], b["type_tree"])
                if isinstance(au, dict):
                    au_status = au.get("status", "ok")
                    au_holes = len(au.get("holes") or au.get("subst_left") or {})
                else:
                    au_status = "returned_non_dict"
            except Exception as exc:
                au_status = f"refused:{type(exc).__name__}"
            shared_mech = sorted(a["mechanisms"] & b["mechanisms"])
            pairs.append({
                "left": a["name"],
                "right": b["name"],
                "same_module": a["module"] == b["module"],
                "same_type_key": a["type_key"] == b["type_key"],
                "same_skeleton_key": a["skeleton_key"] == b["skeleton_key"],
                "name_token_jaccard": round(
                    len(set(a["name_tokens"]) & set(b["name_tokens"]))
                    / max(1, len(set(a["name_tokens"]) | set(b["name_tokens"]))),
                    3,
                ),
                "shared_mechanisms": shared_mech,
                "anti_unify_status": au_status,
                "anti_unify_holes": au_holes,
            })
    return {
        "candidates_found": [d["name"] for d in present],
        "candidates_missing": [n for n in candidates if n not in by_name],
        "pair_count": len(pairs),
        "pairs": pairs,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--db", required=True, help="SQLite corpus DB path")
    ap.add_argument("--queries", required=True, help="Query JSONL path")
    ap.add_argument("--mechanism-exp", action="store_true", help="Also run projection obstruction experiment")
    args = ap.parse_args(argv)
    out = run_eval(Path(args.db), Path(args.queries))
    if args.mechanism_exp:
        out["mechanism_experiment"] = run_mechanism_experiment(Path(args.db))
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
