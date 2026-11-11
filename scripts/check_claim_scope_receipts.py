#!/usr/bin/env python3
"""Operational check: each DERIVED node's claimed scope is contained in its receipt.

OPERATIONAL. This is a consistency check between DAG text and stored receipts. It
makes no formal claim and does not rerun Lean.

What is checked.
- Claim labels are read from the title and statement of every DERIVED node of
  dag/derivation_dag.json by fixed phrase patterns:
  * "zero Classical.choice", "Classical.choice-free", "without Classical.choice",
    or a title starting "Choice-Free" give the label excludes:Classical.choice;
  * "zero sorry" or "zero placeholders" give excludes:sorryAx;
  * a parenthesised "(N theorems" or "(N Lean theorems" (optionally after
    "Slice ..., ") gives theorem_count:N.
- Inventory binding (D02 R11, the PFP empty-audit antibody). Before any evidence
  label is derived, the receipt's dependency map must be non-empty, hold exactly
  theorems_checked rows (an int), and hold a row for every one of the node's
  lean_theorems (a non-empty list). Otherwise the node is refused as
  INVENTORY_INCOMPLETE: an audit over zero or missing rows is not evidence that an
  axiom is absent.
- Evidence labels are recomputed from the node's receipt_json
  (docs/*_verification.json): excludes:A when A is outside the receipt's
  allowed_axioms and outside every theorem's dependency list; theorem_count:N when
  N is the receipt's theorems_checked, or N is the number of the node's
  lean_theorems and every one of them has a dependency row in the receipt.
- A claim label outside the evidence label set is the finding
  CLAIM_SCOPE_EXCEEDS_EVIDENCE (the PFP scope-subset predicate). A scoped claim on a
  node with no receipt, or with a receipt not marked verified, is refused
  (RECEIPT_MISSING, RECEIPT_UNVERIFIED): an absent gate is not evidence.
- Auditor policy. code/python/src/wdp/standalone_calculi/axiom_auditor.py declares
  its own ALLOWED_AXIOMS (read here with ast, not imported). A Lean module is bound
  to that auditor when some DAG node with that lean_module has a python_module in
  the auditor's package. A node that claims excludes:A for such a module while the
  auditor allows A is reported as AUDITOR_WIDER_THAN_CLAIM. The receipt, not the
  auditor, is the node's evidence, so this is reported but only refused with
  --strict-auditor.
- A top-level DAG key with a verdict name (verified, status, passed, ...) is refused
  as PRODUCER_VERDICT_FIELD: the verdict is computed here, never read.
- The top-level claim_hygiene_scope text is read for "N derived", "N theorems" and
  "N Lean modules" and compared with the DAG's DERIVED node count, the lean_inventory
  theorem total and the lean_inventory module count (GLOBAL_SCOPE_COUNT_MISMATCH).
  On origin/main at wave D that text is stale (75 derived, 1276 theorems, 54
  modules), so the CLI exits 1 there until the DAG text is regenerated.
  --global-advisory reports these rows as advisories instead; the unittest on the
  current DAG excludes this code on purpose.
- A receipt_json path that resolves outside the repository root is refused as
  RECEIPT_MISSING. Malformed dependency rows (a non-string axiom) are refused as
  RECEIPT_UNVERIFIED; a malformed lean_inventory is MALFORMED_DAG.

Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120:
operads/catalog/contracts/v1/adversary_scope_falsifier.json (NOT_SUBSET_FIELDS over
claim_scope and evidence_scope) and scope_falsifier_fixtures.json (the four fixture
cases are replayed in the unittest); HP_AUTOP_001 and HP_PY_011 (fail closed when the
receipt is absent). The code is written anew.

Limits: claim labels come from fixed phrase patterns. A phrase scoped to named
theorems (for example "All Iff forms are axiom-free"), any other "N ... theorems"
count phrase, and any Classical.choice mention not read by the patterns above, are
listed under unparsed_scope_phrases and not decided. Exit 0 when nothing is refused, 1 when a
refusal code fires, 2 on malformed input.

AuthorityEffect: None; operational consistency check.
"""
from __future__ import annotations

import argparse
import ast
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DAG = ROOT / "dag/derivation_dag.json"
AUDITOR = ROOT / "code/python/src/wdp/standalone_calculi/axiom_auditor.py"

REFUSAL_CODES = (
    "CLAIM_SCOPE_EXCEEDS_EVIDENCE",
    "RECEIPT_MISSING",
    "RECEIPT_UNVERIFIED",
    "INVENTORY_INCOMPLETE",
    "AUDITOR_WIDER_THAN_CLAIM",
    "GLOBAL_SCOPE_COUNT_MISMATCH",
    "NO_CLAIMS_EXTRACTED",
    "PRODUCER_VERDICT_FIELD",
    "MALFORMED_DAG",
)

# Verdict-bearing top-level keys are refused: a verdict is computed, never read.
# Whole-key match, from PFP@8050c66:pfp/infrastructure/tower_research/reach/targets.py
# (VERDICT_KEY_RE).
VERDICT_KEY_RE = re.compile(
    r"^(is_.*|has_.*|.*_verified|.*_residual|.*_anticommute|verified|passes|passed|valid|ok|"
    r"accepted|verdict|outcome|grade|status|differential_squared|certified|pro[v]ed)$",
    re.IGNORECASE,
)

# Expected codes for the anti-hollow probe battery of scripts/check_mutation_census.py.
PROBE_CODES = {"empty": "MALFORMED_DAG", "verdict": "PRODUCER_VERDICT_FIELD",
               "flags_for_data": "MALFORMED_DAG"}

AXIOM_CLAIMS = (
    (re.compile(r"\bzero Classical\.choice\b"), "Classical.choice"),
    (re.compile(r"\bClassical\.choice-free\b"), "Classical.choice"),
    (re.compile(r"\bwithout Classical\.choice\b"), "Classical.choice"),
    (re.compile(r"\bzero sorry\b"), "sorryAx"),
    (re.compile(r"\bzero placeholders\b"), "sorryAx"),
)
TITLE_CHOICE_FREE = re.compile(r"^Choice-Free\b")
COUNT_CLAIM = re.compile(r"\((?:Slices? [^,()]*,\s*)?(\d+) (?:Lean )?theorems\b")
UNPARSED = re.compile(r"\baxiom-free\b|\bno axioms\b|\bchoice-free\b", re.IGNORECASE)
# Listed (never decided) when no claim pattern covers them.
UNPARSED_EXTRA = re.compile(r"\b\d+ (?:[\w.]+ ){0,3}theorems\b|\bClassical\.choice\b")
GLOBAL_DERIVED = re.compile(r"\b(\d+) derived\b|\bDERIVED \((\d+)\)")
GLOBAL_THEOREMS = re.compile(r"\b(\d+) (?:constructive Lean [\d.]+ )?theorems\b")
GLOBAL_MODULES = re.compile(r"\b(\d+) (?:Lean )?modules\b")


class MalformedInput(ValueError):
    pass


def scope_exceeds(claim_scope, evidence_scope) -> list:
    """The PFP NOT_SUBSET_FIELDS predicate: claim labels outside the evidence labels."""
    return sorted(set(claim_scope) - set(evidence_scope))


def claim_labels(node: dict) -> set[str]:
    text = str(node.get("title", "")) + "\n" + str(node.get("statement", ""))
    labels = set()
    for pattern, axiom in AXIOM_CLAIMS:
        if pattern.search(text):
            labels.add("excludes:" + axiom)
    if TITLE_CHOICE_FREE.search(str(node.get("title", ""))):
        labels.add("excludes:Classical.choice")
    for match in COUNT_CLAIM.finditer(str(node.get("statement", ""))):
        labels.add("theorem_count:" + match.group(1))
    return labels


def unparsed_phrases(node: dict) -> list[str]:
    text = str(node.get("title", "")) + "\n" + str(node.get("statement", ""))
    covered = [(mt.start(), mt.end()) for pattern, _ in AXIOM_CLAIMS for mt in pattern.finditer(text)]
    covered += [(mt.start(), mt.end()) for mt in COUNT_CLAIM.finditer(text)]
    title = TITLE_CHOICE_FREE.match(text)
    if title:
        covered.append((title.start(), title.end()))

    def inside(match):
        return any(a <= match.start() and match.end() <= b for a, b in covered)

    out = []
    for match in UNPARSED.finditer(text):
        if text[:match.start()].endswith("Classical."):
            continue  # parsed by AXIOM_CLAIMS
        if inside(match):
            continue
        out.append(text[max(0, match.start() - 60):match.end() + 20].replace("\n", " "))
    for match in UNPARSED_EXTRA.finditer(text):
        if inside(match):
            continue
        out.append(text[max(0, match.start() - 60):match.end() + 20].replace("\n", " "))
    return out


def inventory_gap(receipt: dict, node_theorems) -> str | None:
    """None when the receipt's dependency rows bind the node's theorems; else the gap."""
    deps = receipt.get("dependencies")
    checked = receipt.get("theorems_checked")
    if not isinstance(deps, dict) or not deps:
        return "receipt has no dependency rows"
    if type(checked) is not int or len(deps) != checked:
        return "dependency rows %d != theorems_checked %r" % (len(deps), checked)
    if not isinstance(node_theorems, list) or not node_theorems:
        return "node lists no lean_theorems"
    missing = [t for t in node_theorems if not isinstance(t, str) or t not in deps]
    if missing:
        return "node theorems without a dependency row: " + ", ".join(map(str, missing[:5]))
    return None


def evidence_labels(receipt: dict, node_theorems: list) -> set[str]:
    deps = receipt.get("dependencies")
    allowed = receipt.get("allowed_axioms")
    if not isinstance(deps, dict) or not isinstance(allowed, list):
        raise MalformedInput("receipt lacks dependencies or allowed_axioms")
    if not all(isinstance(a, str) for a in allowed):
        raise MalformedInput("receipt allowed_axioms holds a non-string")
    used = set(allowed)
    for axioms in deps.values():
        if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
            raise MalformedInput("receipt dependency row is not a list of strings")
        used.update(axioms)
    labels = {"excludes:" + a for a in ("Classical.choice", "sorryAx", "propext", "Quot.sound")
              if a not in used}
    if type(receipt.get("theorems_checked")) is int:
        labels.add("theorem_count:" + str(receipt["theorems_checked"]))
    if node_theorems and all(isinstance(t, str) and t in deps for t in node_theorems):
        labels.add("theorem_count:" + str(len(node_theorems)))
    return labels


def auditor_allowed(path: Path = AUDITOR):
    """ALLOWED_AXIOMS of the auditor, read from its source with ast; None if absent."""
    if not path.is_file():
        return None
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for stmt in tree.body:
        if isinstance(stmt, ast.Assign) and any(
                isinstance(t, ast.Name) and t.id == "ALLOWED_AXIOMS" for t in stmt.targets):
            value = ast.literal_eval(stmt.value)
            return frozenset(value)
    return None


def auditor_modules(nodes: list, package_prefix: str) -> set[str]:
    out = set()
    for node in nodes:
        pm = node.get("python_module")
        module = node.get("artifacts", {}).get("lean_module")
        if isinstance(pm, str) and pm.startswith(package_prefix) and module:
            out.add(module)
    return out


def _first_int(pattern: re.Pattern, text: str):
    match = pattern.search(text)
    if not match:
        return None
    return int(next(g for g in match.groups() if g is not None))


def global_scope_findings(data: dict) -> list[dict]:
    scope = data.get("claim_hygiene_scope", {})
    text = " ".join(str(v) for v in scope.values()) if isinstance(scope, dict) else ""
    inventory = data.get("lean_inventory", [])
    actual = {
        "derived": sum(1 for n in data["nodes"] if n.get("bucket") == "DERIVED"),
        "theorems": sum(e.get("theorems_checked", 0) for e in inventory),
        "modules": len(inventory),
    }
    claimed = {"derived": _first_int(GLOBAL_DERIVED, text),
               "theorems": _first_int(GLOBAL_THEOREMS, text),
               "modules": _first_int(GLOBAL_MODULES, text)}
    out = []
    for key in ("derived", "theorems", "modules"):
        if claimed[key] is not None and claimed[key] != actual[key]:
            out.append({"code": "GLOBAL_SCOPE_COUNT_MISMATCH", "node": "claim_hygiene_scope",
                        "label": key, "claimed": claimed[key], "evidence": actual[key]})
    return out


def check_dag(data, root: Path = ROOT, auditor_path: Path = AUDITOR,
              strict_auditor: bool = False, global_advisory: bool = False) -> dict:
    """Return {"refusals": [...], "advisories": [...], ...}; never raises on content."""
    refusals: list[dict] = []
    advisories: list[dict] = []
    if isinstance(data, dict):
        for key in sorted(k for k in data if isinstance(k, str) and VERDICT_KEY_RE.match(k)):
            refusals.append({"code": "PRODUCER_VERDICT_FIELD", "node": None, "key": key})
    if (not isinstance(data, dict) or not isinstance(data.get("nodes"), list)
            or not data["nodes"] or not all(isinstance(n, dict) for n in data["nodes"])
            or not isinstance(data.get("lean_inventory", []), list)
            or not all(isinstance(e, dict) and type(e.get("theorems_checked", 0)) is int
                       for e in data.get("lean_inventory", []))):
        return {"refusals": refusals + [{"code": "MALFORMED_DAG", "node": None,
                                         "detail": "no non-empty node list"}],
                "advisories": [], "nodes_with_claims": 0, "claims": 0}
    nodes = data["nodes"]
    for n in nodes:
        if not isinstance(n.get("artifacts", {}), dict) or not isinstance(n.get("id"), str):
            return {"refusals": refusals + [{"code": "MALFORMED_DAG", "node": n.get("id"),
                                             "detail": "node without id or artifacts object"}],
                    "advisories": [], "nodes_with_claims": 0, "claims": 0}
    allowed_by_auditor = auditor_allowed(auditor_path)
    package = ""
    bound = set()
    if allowed_by_auditor is not None:
        try:
            package = auditor_path.resolve().parent.relative_to(root.resolve()).as_posix() + "/"
        except ValueError:
            package = auditor_path.parent.as_posix() + "/"
        bound = auditor_modules(nodes, package)
    claims_total = 0
    nodes_with_claims = 0
    unparsed = []
    receipt_cache: dict[str, dict] = {}
    for node in nodes:
        if node.get("bucket") != "DERIVED":
            continue
        labels = claim_labels(node)
        unparsed += [{"node": node["id"], "text": t} for t in unparsed_phrases(node)]
        if not labels:
            continue
        nodes_with_claims += 1
        claims_total += len(labels)
        artifacts = node.get("artifacts", {})
        rec_rel = artifacts.get("receipt_json")
        inside_root = False
        if isinstance(rec_rel, str):
            try:
                (root / rec_rel).resolve().relative_to(root.resolve())
                inside_root = True
            except ValueError:
                inside_root = False
        if not inside_root or not (root / rec_rel).is_file():
            refusals.append({"code": "RECEIPT_MISSING", "node": node["id"],
                             "claims": sorted(labels), "receipt": rec_rel})
            continue
        if rec_rel not in receipt_cache:
            try:
                receipt_cache[rec_rel] = json.loads((root / rec_rel).read_text(encoding="utf-8"))
            except (OSError, ValueError) as exc:
                refusals.append({"code": "RECEIPT_MISSING", "node": node["id"],
                                 "receipt": rec_rel, "detail": str(exc)})
                continue
        receipt = receipt_cache[rec_rel]
        if not isinstance(receipt, dict) or receipt.get("verified") is not True:
            refusals.append({"code": "RECEIPT_UNVERIFIED", "node": node["id"], "receipt": rec_rel})
            continue
        node_theorems = artifacts.get("lean_theorems", [])
        gap = inventory_gap(receipt, node_theorems)
        if gap:
            refusals.append({"code": "INVENTORY_INCOMPLETE", "node": node["id"], "receipt": rec_rel,
                             "claims": sorted(labels), "detail": gap})
            continue
        try:
            evidence = evidence_labels(receipt, list(node_theorems))
        except MalformedInput as exc:
            refusals.append({"code": "RECEIPT_UNVERIFIED", "node": node["id"], "receipt": rec_rel,
                             "detail": str(exc)})
            continue
        excess = scope_exceeds(labels, evidence)
        if excess:
            refusals.append({"code": "CLAIM_SCOPE_EXCEEDS_EVIDENCE", "node": node["id"],
                             "receipt": rec_rel, "claim_scope": sorted(labels),
                             "evidence_scope": sorted(evidence), "excess": excess})
        module = artifacts.get("lean_module")
        if allowed_by_auditor is not None and module in bound:
            wider = sorted(lbl for lbl in labels if lbl.startswith("excludes:")
                           and lbl.split(":", 1)[1] in allowed_by_auditor)
            if wider:
                row = {"code": "AUDITOR_WIDER_THAN_CLAIM", "node": node["id"], "lean_module": module,
                       "auditor": package + auditor_path.name,
                       "auditor_allowed_axioms": sorted(allowed_by_auditor), "claims": wider}
                (refusals if strict_auditor else advisories).append(row)
    if claims_total == 0:
        refusals.append({"code": "NO_CLAIMS_EXTRACTED", "node": None,
                         "detail": "no DERIVED node carries a parsed scope claim"})
    (advisories if global_advisory else refusals).extend(global_scope_findings(data))
    return {"refusals": refusals, "advisories": advisories, "nodes_with_claims": nodes_with_claims,
            "claims": claims_total, "auditor_bound_modules": sorted(bound),
            "unparsed_scope_phrases": unparsed}


def codes(report: dict) -> list[str]:
    return sorted({r["code"] for r in report["refusals"]})


# Probe entry for scripts/check_mutation_census.py (anti-hollow battery).
def probe_codes(payload) -> list[str]:
    return codes(check_dag(payload))


def probe_positive():
    return json.loads(DEFAULT_DAG.read_text(encoding="utf-8"))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--dag", type=Path, default=DEFAULT_DAG)
    ap.add_argument("--strict-auditor", action="store_true",
                    help="refuse AUDITOR_WIDER_THAN_CLAIM instead of reporting it")
    ap.add_argument("--global-advisory", action="store_true",
                    help="report GLOBAL_SCOPE_COUNT_MISMATCH as an advisory instead of refusing it")
    args = ap.parse_args(argv)
    try:
        data = json.loads(args.dag.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(json.dumps({"refusals": [{"code": "MALFORMED_DAG", "detail": str(exc)}]}))
        return 2
    report = check_dag(data, strict_auditor=args.strict_auditor,
                       global_advisory=args.global_advisory)
    report["label"] = "OPERATIONAL"
    report["refusal_codes"] = codes(report)
    print(json.dumps(report, indent=1, sort_keys=True))
    if any(r["code"] == "MALFORMED_DAG" for r in report["refusals"]):
        return 2
    print("REFUSED" if report["refusals"] else "PASS")
    return 1 if report["refusals"] else 0


if __name__ == "__main__":
    sys.exit(main())
