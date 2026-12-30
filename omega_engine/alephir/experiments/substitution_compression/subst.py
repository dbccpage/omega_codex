"""Substitution-rule compression candidate for Aleph IR records.

AuthorityEffect: None. Opt-in experiment; not part of the production
Ball path and not a production format.

Research question (only): can a rule learned from actual substitutions
in related declaration bodies reconstruct their ordered residuals more
cheaply than storing those residuals?

Rule language (finite, declared in FORMAT.md): a rule is a template
tree in the exporter's tree encoding with named holes, produced by the
existing owner `aleph_ir.generalize.anti_unify` from a pair of real
training trees, plus the ordered list of its hole names in
first-occurrence traversal order. A tree is encoded under a rule as
the rule index and the ordered residuals (the substitution images, in
hole order). Residuals are stored literally; there is no recursive
rule application and no bit packing.

Matching is purely structural on de Bruijn trees. Binder *names* are
never consulted: the exporter erases them from trees, and the separate
`type_binders`/`body_binders` record fields are stored literally in
every encoding, baselines included. Shared binder identity is never
inferred from equal spellings.

Every cost is charged: rule dictionary (once, fixed), rule references,
escape tags, residuals, literal exceptions, non-tree fields, envelope,
manifests and receipts are all inside the measured archives; the
benchmark adds the decoder source size as the incremental-decoder
charge. Costs are measured bytes (raw and zlib-9, the identical codec
for every candidate), never the declared-cost convention of
`aleph_ir.compression`.
"""
from __future__ import annotations

import sys
import time
import zlib
from pathlib import Path


from aleph_ir.domain.generalize import anti_unify, substitute, _free_var_refusal  # noqa: E402
from aleph_ir.domain.ir import CHILD_POS  # noqa: E402
from aleph_ir.infrastructure.production_archive import ProductionRefusal, _dag_archive, _envelope, _string_table, canon_record, dumps, unpack_records  # noqa: E402

SCHEMA = "aleph_ir.subst-exp/v1"
DEFAULT_NODE_BUDGET = 10_000_000


class SubstRefusal(Exception):
    def __init__(self, code, detail=""):
        super().__init__(code if not detail else f"{code}: {detail}")
        self.code = code
        self.detail = detail


# ---------------------------------------------------------------- trees

def tree_bytes(tree) -> int:
    return len(dumps(tree).encode("utf-8"))


def node_count(tree) -> int:
    if not isinstance(tree, list):
        return 1
    return 1 + sum(node_count(part) for part in tree[1:]
                   if isinstance(part, list))


def expansion_cost(template, image_cost):
    """``node_count(substitute(template, theta))`` without building it.

    ``image_cost`` maps hole names to their images' node counts. Holes
    count only in child positions (or at the root), exactly where
    ``substitute`` replaces them; metadata lists are counted as copied.
    Used to refuse an over-budget expansion before materializing it
    (ALEPHIR_REFACTOR_004).
    """
    if not isinstance(template, list):
        return 1
    if len(template) == 2 and template[0] == "hole":
        if template[1] not in image_cost:
            raise SubstRefusal("corrupt-archive", f"unknown hole {template[1]!r}")
        return image_cost[template[1]]
    children = CHILD_POS.get(template[0], ()) if template else ()
    total = 1
    for index, part in enumerate(template):
        if index == 0 or not isinstance(part, list):
            continue
        total += expansion_cost(part, image_cost) if index in children \
            else node_count(part)
    return total


def _depth_delta(tag, index):
    """Binder-depth change when descending into child `index` of `tag`."""
    if tag in ("pi", "lam"):
        return 1 if index == 3 else 0
    if tag == "let":
        return 1 if index == 4 else 0
    return 0


def match_template(template, tree, depth=0):
    """Return the substitution {hole: image} if `tree` matches
    `template`, else None. Images must be closed at their occurrence
    depth (no capture, no escaping index), reusing the owner's scope
    check. Repeated holes must take equal images."""
    theta = {}

    def walk(tmpl, node, depth):
        if not isinstance(tmpl, list) or not tmpl:
            return False
        if tmpl[0] == "hole":
            if len(tmpl) != 2:
                return False
            if _free_var_refusal(node, depth) is not None:
                return False
            name = tmpl[1]
            if name in theta:
                return theta[name] == node
            theta[name] = node
            return True
        if not isinstance(node, list) or len(node) != len(tmpl):
            return False
        if node[0] != tmpl[0]:
            return False
        tag = tmpl[0]
        child_pos = CHILD_POS.get(tag, ())
        for index in range(1, len(tmpl)):
            if index in child_pos:
                if not walk(tmpl[index], node[index],
                            depth + _depth_delta(tag, index)):
                    return False
            elif tmpl[index] != node[index]:
                return False
        return True

    if not walk(template, tree, depth):
        return None
    return theta


def hole_order(template):
    """Hole names in first-occurrence traversal order."""
    order = []

    def walk(tmpl):
        if not isinstance(tmpl, list) or not tmpl:
            return
        if tmpl[0] == "hole":
            if tmpl[1] not in order:
                order.append(tmpl[1])
            return
        child_pos = CHILD_POS.get(tmpl[0], ())
        for index in range(1, len(tmpl)):
            if index in child_pos:
                walk(tmpl[index])

    walk(template)
    return order


def rule_ref_bytes(rule_index, residuals):
    return len(dumps({"r": rule_index, "res": residuals}).encode("utf-8"))


# ---------------------------------------------------------------- mining

def _signature(tree):
    if not isinstance(tree, list) or not tree:
        return ("invalid",)
    return (tree[0], len(tree))


def mine_rules(train_trees, *, max_tree_nodes=4000, max_pairs=6000,
               progress=None):
    """Greedy rule mining over training trees only.

    Candidate templates come from pairwise `anti_unify` (the existing
    owner) inside signature groups. Each greedy round picks the
    template with the largest total positive saving over still
    uncovered trees, charging the template's own bytes once. Returns
    (rules, report) where each rule is {"template", "holes"}.
    """
    report = {"trees_considered": 0, "trees_too_large": 0,
              "pairs_attempted": 0, "pairs_refused": {},
              "pairs_proposed": 0, "rounds": 0}
    sized = []
    for tree in train_trees:
        nodes = node_count(tree)
        if nodes > max_tree_nodes:
            report["trees_too_large"] += 1
            continue
        if nodes < 8:
            continue
        sized.append((tree_bytes(tree), tree))
    report["trees_considered"] = len(sized)
    groups = {}
    for size, tree in sized:
        groups.setdefault(_signature(tree), []).append((size, tree))
    templates = {}  # dumps(template) -> template
    pair_budget = max_pairs
    for signature in sorted(groups, key=lambda s: str(s)):
        members = sorted(groups[signature], key=lambda item: -item[0])
        for i in range(len(members)):
            if pair_budget <= 0:
                break
            for j in range(i + 1, len(members)):
                if pair_budget <= 0:
                    break
                # Only pairs of comparable size can pay for a template.
                if members[j][0] * 2 < members[i][0]:
                    break
                pair_budget -= 1
                report["pairs_attempted"] += 1
                result = anti_unify(members[i][1], members[j][1])
                if result.get("status") != "proposed":
                    code = result.get("refusal") or "unknown"
                    report["pairs_refused"][code] = \
                        report["pairs_refused"].get(code, 0) + 1
                    continue
                template = result["template"]
                if not hole_order(template):
                    continue  # identical trees: the DAG baseline owns those
                report["pairs_proposed"] += 1
                templates.setdefault(dumps(template), template)
    if progress:
        progress(f"templates proposed: {len(templates)}")
    # Precompute matches: template -> {tree_key: (residuals, saving)}
    tree_keys = {}
    for size, tree in sized:
        tree_keys.setdefault(dumps(tree), tree)
    uncovered = set(tree_keys)
    matches = {}
    for key, template in templates.items():
        order = hole_order(template)
        per_tree = {}
        for tree_key in uncovered:
            tree = tree_keys[tree_key]
            theta = match_template(template, tree)
            if theta is None:
                continue
            residuals = [theta[name] for name in order]
            saving = tree_bytes(tree) - rule_ref_bytes(0, residuals)
            if saving > 0:
                per_tree[tree_key] = saving
        if per_tree:
            matches[key] = (template, per_tree)
    rules = []
    while matches:
        best_key, best_gain = None, 0
        for key, (template, per_tree) in matches.items():
            gain = sum(per_tree[k] for k in per_tree if k in uncovered) \
                - tree_bytes(template)
            if gain > best_gain:
                best_key, best_gain = key, gain
        if best_key is None:
            break
        template, per_tree = matches.pop(best_key)
        rules.append({"template": template, "holes": hole_order(template)})
        report["rounds"] += 1
        uncovered -= {k for k in per_tree if k in uncovered}
        if progress:
            progress(f"round {report['rounds']}: gain {best_gain}, "
                     f"uncovered {len(uncovered)}")
    report["rules"] = len(rules)
    report["uncovered_trees"] = len(uncovered)
    return rules, report


# ---------------------------------------------------------------- encode

def encode_tree(tree, rules):
    """Cheapest exact encoding of one tree: literal or (rule, residuals)."""
    literal = {"l": tree}
    best = (len(dumps(literal).encode("utf-8")), literal)
    for index, rule in enumerate(rules):
        theta = match_template(rule["template"], tree)
        if theta is None:
            continue
        residuals = [theta[name] for name in rule["holes"]]
        candidate = {"r": index, "res": residuals}
        size = len(dumps(candidate).encode("utf-8"))
        if size < best[0]:
            best = (size, candidate)
    return best[1]


def encode_records(records, rules):
    if not records:
        raise SubstRefusal("empty-export")
    declarations = []
    stats = {"rule_refs": 0, "literal_trees": 0, "residual_bytes": 0,
             "literal_tree_bytes": 0}
    for row in records:
        record = canon_record(row)
        decl = {k: v for k, v in record.items()
                if k not in ("type_tree", "body_tree")}
        for field, key in (("type", "type_tree"), ("body", "body_tree")):
            tree = record[key]
            if tree is None:
                decl[field] = None
                continue
            encoded = encode_tree(tree, rules)
            if "r" in encoded:
                stats["rule_refs"] += 1
                stats["residual_bytes"] += len(
                    dumps(encoded["res"]).encode("utf-8"))
            else:
                stats["literal_trees"] += 1
                stats["literal_tree_bytes"] += tree_bytes(tree)
            decl[field] = encoded
        declarations.append(decl)
    archive = {"schema": SCHEMA, "authority_effect": "None",
               "encoding": "subst", "declaration_count": len(records),
               "rules": [rule["template"] for rule in rules],
               "declarations": declarations}
    return archive, stats


def prune_unused_rules(archive):
    """Drop rules no declaration references; re-index. One pass."""
    used = set()
    for decl in archive["declarations"]:
        for field in ("type", "body"):
            encoded = decl.get(field)
            if isinstance(encoded, dict) and "r" in encoded:
                used.add(encoded["r"])
    if len(used) == len(archive["rules"]):
        return archive
    remap = {}
    new_rules = []
    for old, template in enumerate(archive["rules"]):
        if old in used:
            remap[old] = len(new_rules)
            new_rules.append(template)
    for decl in archive["declarations"]:
        for field in ("type", "body"):
            encoded = decl.get(field)
            if isinstance(encoded, dict) and "r" in encoded:
                encoded["r"] = remap[encoded["r"]]
    archive["rules"] = new_rules
    return archive


# ---------------------------------------------------------------- decode

def decode_tree(encoded, rules, budget):
    """Reconstruct one tree. `budget` is a one-element list holding the
    remaining node budget; over-budget expansion refuses."""
    if not isinstance(encoded, dict):
        raise SubstRefusal("corrupt-archive", "tree encoding shape")
    if "l" in encoded:
        if set(encoded) != {"l"}:
            raise SubstRefusal("corrupt-archive", "tree encoding shape")
        tree = encoded["l"]
        budget[0] -= node_count(tree)
        if budget[0] < 0:
            raise SubstRefusal("expansion-budget")
        return tree
    if set(encoded) != {"r", "res"}:
        raise SubstRefusal("corrupt-archive", "tree encoding shape")
    index = encoded["r"]
    if not isinstance(index, int) or isinstance(index, bool) \
            or index < 0 or index >= len(rules):
        raise SubstRefusal("missing-rule", str(index))
    template = rules[index]
    order = hole_order(template)
    residuals = encoded["res"]
    if not isinstance(residuals, list) or len(residuals) != len(order):
        raise SubstRefusal("residual-count", f"rule {index}")
    theta = dict(zip(order, residuals))
    # Charge before building (ALEPHIR_REFACTOR_004): an over-budget
    # expansion is refused without being materialized.
    cost = expansion_cost(template, {name: node_count(image)
                                     for name, image in theta.items()})
    if cost > budget[0]:
        raise SubstRefusal("expansion-budget")
    try:
        tree = substitute(template, theta)
    except (KeyError, TypeError, ValueError) as exc:
        raise SubstRefusal("corrupt-archive", str(exc)) from exc
    budget[0] -= cost
    # The decoder re-checks the match: residuals that do not re-match
    # the template (e.g. a repeated hole with divergent images smuggled
    # past `substitute` by construction) are a corrupt archive.
    if match_template(template, tree) != theta:
        raise SubstRefusal("residual-mismatch", f"rule {index}")
    return tree


def decode_records(archive, node_budget=DEFAULT_NODE_BUDGET):
    if not isinstance(archive, dict) or archive.get("encoding") != "subst":
        raise SubstRefusal("corrupt-archive", "unknown encoding")
    if archive.get("schema") != SCHEMA:
        raise SubstRefusal("corrupt-archive", "schema")
    rules = archive.get("rules")
    declarations = archive.get("declarations")
    if not isinstance(rules, list) or not isinstance(declarations, list):
        raise SubstRefusal("corrupt-archive", "archive shape")
    if archive.get("declaration_count") != len(declarations):
        raise SubstRefusal("count-mismatch", "declaration_count")
    budget = [node_budget]
    rows = []
    for decl in declarations:
        row = {k: v for k, v in decl.items() if k not in ("type", "body")}
        row["type_tree"] = decode_tree(decl.get("type"), rules, budget)
        body = decl.get("body")
        row["body_tree"] = None if body is None else decode_tree(
            body, rules, budget)
        rows.append(canon_record(row))
    return rows


# ---------------------------------------------------------------- verify

FIELDS_ORDER = ("schema_version", "module", "source_file", "name", "kind",
                "level_params", "type_tree", "body_tree", "type_binders",
                "body_binders", "deps_type", "deps_body", "extra")


def compare_records(reference, decoded):
    """Ordered, field-by-field comparison. Returns a report dict; the
    same comparison is implemented independently in Rust
    (`aleph-ir-subst-verify`), and only that one counts as independent.
    """
    report = {"ok": False, "count_reference": len(reference),
              "count_decoded": len(decoded), "mismatches": [],
              "field_mismatches": {}}
    if len(reference) != len(decoded):
        report["reasons"] = ["count-mismatch"]
        return report
    for index, (src, dst) in enumerate(zip(reference, decoded)):
        src, dst = canon_record(src), canon_record(dst)
        if src == dst:
            continue
        fields = [f for f in FIELDS_ORDER if src.get(f) != dst.get(f)]
        for field in fields:
            report["field_mismatches"][field] = \
                report["field_mismatches"].get(field, 0) + 1
        report["mismatches"].append(
            {"index": index, "name": src.get("name"), "fields": fields})
    report["ok"] = not report["mismatches"]
    report["reasons"] = [] if report["ok"] else ["record-mismatch"]
    return report


# ---------------------------------------------------------------- baselines

def baseline_archives(records):
    """The three existing encodings, built by the production owners
    exactly as `pack_records` builds them (same code path, all three
    returned instead of only the winner)."""
    dag = _envelope(_dag_archive(records), records)
    out = {"dag": dag}
    strung = _string_table(dag)
    if strung is not None:
        out["dag-strings"] = _envelope(
            {k: v for k, v in strung.items()
             if k not in ("schema", "normal_form", "format_version",
                          "authority_effect", "toolchain", "exporter",
                          "erased_by_export", "declaration_count")},
            records)
    out["literal"] = _envelope(
        {"encoding": "literal", "dictionary": [], "strings": [],
         "declarations": [], "records": [canon_record(r) for r in records],
         "shared_nodes": 0, "literal_nodes": 0}, records)
    return out


def archive_bytes(archive) -> bytes:
    return dumps(archive).encode("utf-8")


def bench_encoding(name, blob, decode_fn, reference):
    started = time.perf_counter()
    ok, detail = decode_fn(blob)
    elapsed = time.perf_counter() - started
    return {"encoding": name, "raw_bytes": len(blob),
            "zlib9_bytes": len(zlib.compress(blob, 9)),
            "decode_seconds": elapsed, "decode_ok": ok,
            "decode_detail": detail}


def benchmark(records, rules, decoder_source_bytes):
    """Full byte account for one record set. Fixed costs (envelope,
    rule dictionary, decoder) are reported separately from amortized
    per-record costs."""
    baselines = baseline_archives(records)
    subst_archive, stats = encode_records(records, rules)
    subst_archive = prune_unused_rules(subst_archive)
    results = {}
    for name, archive in baselines.items():
        blob = archive_bytes(archive)
        results[name] = bench_encoding(
            name, blob,
            lambda b: (compare_records(records, unpack_records(
                __import__("json").loads(b.decode("utf-8"))))["ok"], ""),
            records)
    blob = archive_bytes(subst_archive)
    results["subst"] = bench_encoding(
        "subst", blob,
        lambda b: (compare_records(records, decode_records(
            __import__("json").loads(b.decode("utf-8"))))["ok"], ""),
        records)
    rules_bytes = len(dumps(subst_archive["rules"]).encode("utf-8"))
    results["subst"].update({
        "stats": stats,
        "rules_bytes_fixed": rules_bytes,
        "rules_used": len(subst_archive["rules"]),
        "decoder_source_bytes_incremental": decoder_source_bytes,
        "fixed_bytes": rules_bytes,
        "amortized_bytes_per_record":
            (len(blob) - rules_bytes) / max(1, len(records)),
    })
    return results, subst_archive
