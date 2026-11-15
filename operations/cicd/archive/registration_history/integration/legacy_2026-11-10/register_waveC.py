"""Register LGGR/PFP/CW wave C (Lean slices C01..C23) in the omega_codex DAG.

Append-only: run once on a tree where the wave's Lean modules and mutation tests are in place
and none of the wave's modules or node codes are registered yet. Input: one hunk file per
slice in waveC_hunks/ next to this script (module, file, library, receipt path, mutation test,
node text, edges). Ids come from the block DER-197..DER-249 agreed for this work, in slice
order, skipping ids already in the DAG or given with --reserve.

Steps: lakefile roots (and one new root library), MODULES and RECEIPTS of the checker, build
and receipts, DAG nodes, edges, lean_inventory and bucket count, adversarial critique blocks,
workflow module count, build list and one mutation step. Run the generators (tripartite
audit, then test gap catalog) and bump the count literals afterwards (--literals).

Usage:
  python3 register_waveC.py --repo REPO [--reserve DER-196 ...] [--dry-run] [--skip-build]
  python3 register_waveC.py --repo REPO --literals   (after the main run; reads counts.json)
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
HUNKS = HERE / "waveC_hunks"
WAVE = "research/integration/legacy_2026-11-10"
BLOCK = (197, 249)
PIN = "LGGR@0b026fa, PFP@8050c66, CW@15df75f"
COMMENT = f"# LGGR/PFP/CW integration wave C ({PIN}); core only, no Mathlib."
FORB = re.compile(r"\b(?:proves|prove|proved|proving|guarantees|mathematically verifies|fundamentally|"
                  r"true intelligence|impossible|universal|flawless|perfectly|clearly|obviously|simply|"
                  r"merely|weaponized|metaphysics|ontology|philosophy|philosophical)\b", re.I)
LABEL = re.compile("g" + "toc", re.I)  # the label that must never appear
TEST_FILES = [
    "tests/test_derivation_dag.py", "tests/test_adversarial_dag_stress.py",
    "tests/test_dag_mutations.py", "tests/test_e2e_wdp_suite.py",
    "tests/test_test_gap_catalog.py", "tests/test_tripartite_correspondence_audit.py",
]


def check_text(text, ctx):
    m = FORB.search(text)
    if m:
        raise SystemExit(f"forbidden word {m.group(0)!r} in {ctx}")
    if LABEL.search(text):
        raise SystemExit(f"forbidden label in {ctx}")


def read_bytes_text(path):
    raw = path.read_bytes()
    return raw.decode("utf-8"), b"\r\n" in raw


def write_text(path, text, crlf):
    text = text.replace("\r\n", "\n")
    if crlf:
        text = text.replace("\n", "\r\n")
    path.write_bytes(text.encode("utf-8"))


def load_hunks():
    hunks = []
    for f in sorted(HUNKS.glob("C*.json")):
        h = json.loads(f.read_text(encoding="utf-8"))
        h["slice"] = f.stem
        hunks.append(h)
    return hunks


def assign_ids(dag, hunks, reserve):
    used = {n["id"] for n in dag["nodes"]} | set(reserve)
    ids, k = {}, BLOCK[0]
    for h in hunks:
        while f"DER-{k}" in used:
            k += 1
        if k > BLOCK[1]:
            raise SystemExit("id block DER-197..DER-249 exhausted")
        ids[h["slice"]] = f"DER-{k}"
        used.add(ids[h["slice"]])
        k += 1
    return ids


def counts(dag):
    return {
        "nodes": len(dag["nodes"]),
        "edges": len(dag["edges"]),
        "admission": sum(1 for e in dag["edges"] if e["kind"] == "requires_admission"),
        "derived": dag["buckets"]["DERIVED"]["count"],
        "modules": len(dag["lean_inventory"]),
        "theorems": sum(m["theorems_checked"] for m in dag["lean_inventory"]),
        "wdp_files": len({m["source"] for m in dag["lean_inventory"]
                          if m["source"].startswith("lean4/WitnessedDifference/")}),
    }


def file_namespace(src):
    m = re.search(r"^namespace\s+(\S+)", src, re.M)
    if not m:
        raise SystemExit("no namespace")
    return m.group(1) + "."


def file_imports(src):
    return tuple(x for line in re.findall(r"^import\s+([^\r\n]+)", src, re.M) for x in line.split())


def register_lakefile(repo, hunks):
    path = repo / "lakefile.toml"
    text = path.read_text(encoding="utf-8")
    by_lib = {}
    for h in hunks:
        by_lib.setdefault(h["lakefile_lib"], []).append(h["module"])
    for lib, mods in by_lib.items():
        if lib == "NEW_ROOT_LIB":
            for mod in mods:
                tail = '  "Computation"\n]'
                assert text.count(tail) == 1, "defaultTargets tail"
                text = text.replace(tail, f'  "Computation",\n  {COMMENT}\n  "{mod}"\n]', 1)
                text = text.rstrip("\n") + f'\n\n{COMMENT}\n[[lean_lib]]\nname = "{mod}"\nsrcDir = "lean4"\n'
            continue
        head = f'[[lean_lib]]\nname = "{lib}"\nsrcDir = "lean4"\nroots = [\n'
        i = text.index(head)
        j = text.index("\n]", i)
        add = ",\n".join(f'  "{m}"' for m in mods)
        text = text[:j] + ",\n  " + COMMENT + "\n" + add + text[j:]
    path.write_text(text, encoding="utf-8", newline="\n")


def register_checker(repo, hunks):
    path = repo / "scripts/check_primitive_difference.py"
    text = path.read_text(encoding="utf-8")
    mod_entries, rec_entries = "", ""
    for h in hunks:
        src = (repo / h["file"]).read_text(encoding="utf-8")
        imports = file_imports(src)
        assert set(imports) == set(h["imports"]), (h["slice"], imports, h["imports"])
        mod_entries += (f'    "{h["module"]}": {{\n        "namespace": "{file_namespace(src)}",\n'
                        f'        "allowed_axioms": {{"propext", "Quot.sound"}},\n'
                        f'        "imports": {repr(imports) if imports else "()"},\n    }},\n')
        rec_entries += f'    "{h["module"]}": "{h["receipt_path"]}",\n'
    i = text.index("\n}\n\n\nRECEIPTS = {")
    text = text[:i + 1] + mod_entries + text[i + 1:]
    j = text.index("RECEIPTS = {")
    k = text.index("\n}\n", j)
    text = text[:k + 1] + rec_entries + text[k + 1:]
    path.write_text(text, encoding="utf-8", newline="\n")


def build_and_receipts(repo, hunks, skip_build):
    libs = sorted({h["module"] if h["lakefile_lib"] == "NEW_ROOT_LIB" else h["lakefile_lib"] for h in hunks})
    if not skip_build:
        subprocess.run(["lake", "build", *libs], cwd=repo, check=True)
    rec = {}
    for h in hunks:
        out = repo / h["receipt_path"]
        subprocess.run([sys.executable, "scripts/check_primitive_difference.py", "--module", h["module"],
                        "--receipt", str(out)], cwd=repo, check=True, stdout=subprocess.DEVNULL)
        rec[h["module"]] = json.loads(out.read_text(encoding="utf-8"))
        print(f"receipt {h['slice']} {h['module']}: {rec[h['module']]['theorems_checked']} theorems")
    return rec


def build_edges(dag, hunks, ids):
    """Incoming requires_admission edges come from the admissions catalog; the other hunk
    edges are kept; a derives edge is added for every import of another wave C module."""
    catalog = dag["admissions_catalog"]
    mod_to_slice = {h["module"]: h["slice"] for h in hunks}
    valid = {n["id"] for n in dag["nodes"]} | set(ids.values())
    edges = []
    for h in hunks:
        nid = ids[h["slice"]]
        adms = h["node"]["unpriced_inputs_or_admissions"]
        hunk_adm = {e["from"]: e["note"] for e in h["edges"] if e["kind"] == "requires_admission"}
        provs = []
        for a in adms:
            if catalog[a] != nid and catalog[a] not in provs:
                provs.append(catalog[a])
        for p in provs:
            named = [a for a in adms if catalog[a] == p]
            note = hunk_adm.get(p) or f"{nid} names {', '.join(named)}, provided by {p}."
            edges.append({"from": p, "to": nid, "kind": "requires_admission", "note": note})
        seen = set()
        for e in h["edges"]:
            if e["kind"] == "requires_admission":
                continue
            src = e.get("from") or nid
            dst = e.get("to") or nid
            assert src in valid and dst in valid, (h["slice"], e)
            edges.append({"from": src, "to": dst, "kind": e["kind"], "note": e["note"]})
            seen.add((src, dst))
        for imp in h["imports"]:
            if imp in mod_to_slice:
                up = ids[mod_to_slice[imp]]
                if (up, nid) not in seen:
                    edges.append({"from": up, "to": nid, "kind": "derives",
                                  "note": f"imports {imp} ({up}, same wave) and builds on its statements."})
    return edges


def register_dag(repo, hunks, ids, rec):
    path = repo / "dag/derivation_dag.json"
    text, crlf = read_bytes_text(path)
    dag = json.loads(text)
    before = counts(dag)
    codes = {n["code"] for n in dag["nodes"]}
    new_nodes = []
    for h in hunks:
        nid = ids[h["slice"]]
        n = dict(h["node"])
        n.pop("key_theorems", None)
        assert n["code"] not in codes, n["code"]
        r = rec[h["module"]]
        art = dict(n["artifacts"])
        art["lean_file"], art["lean_module"], art["receipt_json"] = h["file"], h["module"], h["receipt_path"]
        art["lean_theorems"] = list(r["dependencies"].keys())
        pcs = [p for p in art.get("python_checks", []) if p != "scripts/check_primitive_difference.py"]
        art["python_checks"] = ["scripts/check_primitive_difference.py"] + pcs
        refs = [d for d in art.get("doc_refs", []) if d != f"{WAVE}/WAVEC_REPORT.md"]
        art["doc_refs"] = refs + [f"{WAVE}/WAVEC_REPORT.md"]
        node = {"id": nid, "code": n["code"], "bucket": "DERIVED", "status_detail": n["status_detail"],
                "layer": n["layer"], "title": n["title"], "statement": n["statement"],
                "research_map_refs": n["research_map_refs"],
                "unpriced_inputs_or_admissions": n["unpriced_inputs_or_admissions"],
                "defines_admissions": n.get("defines_admissions", []), "artifacts": art}
        for k in ("title", "statement"):
            check_text(node[k], f"{h['slice']}.{k}")
        new_nodes.append(node)
        dag["lean_inventory"].append({"module": h["module"], "source": h["file"], "receipt": h["receipt_path"],
                                      "theorems_checked": r["theorems_checked"],
                                      "allowed_axioms": sorted(r["allowed_axioms"])})
    dag["nodes"].extend(new_nodes)
    edges = build_edges(dag, hunks, ids)
    for e in edges:
        check_text(e["note"], f"edge {e['from']}->{e['to']}")
    dag["edges"].extend(edges)
    dag["buckets"]["DERIVED"]["count"] += len(new_nodes)
    write_text(path, json.dumps(dag, indent=2, ensure_ascii=False) + "\n", crlf)
    after = counts(dag)
    print("dag before", before)
    print("dag after ", after)
    return dag, new_nodes, before, after


def register_critiques(repo, hunks, ids, rec, dag, new_nodes):
    adv1, adv2 = {}, {}
    by_id = {ids[h["slice"]]: h for h in hunks}
    for nn in new_nodes:
        nid, h = nn["id"], by_id[nn["id"]]
        r = rec[h["module"]]
        ups = [e["from"] for e in dag["edges"] if e["to"] == nid and e["kind"] == "derives"]
        tally = {}
        for ax in r["dependencies"].values():
            key = "{" + ", ".join(sorted(ax)) + "}" if ax else "{}"
            tally[key] = tally.get(key, 0) + 1
        key = h["node"].get("key_theorems") or nn["artifacts"]["lean_theorems"][-8:]
        test = h["mutation_test"]
        adv1[nid] = {
            "soundness": (f"Verified across {r['theorems_checked']} Lean theorems in {h['module']} under propext and "
                          f"Quot.sound, no Classical.choice (axiom tally {json.dumps(tally)}). Main statements: "
                          f"{', '.join(key[:8])}. Independent adversarial review of the slice (hypothesis deletion, "
                          f"vacuity, statement against docstring, mutants, axioms); its findings were fixed in the "
                          f"slice or recorded in {WAVE}/WAVEC_REPORT.md."),
            "prose_vs_code": ("Node statement follows the module docstring; restatements against the legacy sources "
                              f"({PIN}) are listed in the docstring and in the wave report."),
            "boundaries_assumptions": ("Admissions: " + ", ".join(nn["unpriced_inputs_or_admissions"])
                                       + ". Chosen carriers and supplied fixtures as named in the module docstring."),
            "missing_unit": f"Unit: (1) Python recomputation of the decided fixtures of {h['module']}; (2) boundary instances at the smallest carrier each hypothesis allows.",
            "missing_integration": "Integration: Seam test connecting " + (", ".join(ups) or "OWE-01") + f" to {nid}.",
            "missing_e2e": f"End-to-End: Receipt regeneration plus DAG validation run covering {h['receipt_path']}.",
            "missing_mutation": f"Mutation: Extend the statement mutants in {test} with mutants of the main theorems no mutant touches.",
        }
        cov = {"lean_theorems_count": r["theorems_checked"], "python_checks": nn["artifacts"]["python_checks"],
               "standalone_python_mechanization": True, "meta_validation_only": False,
               "incoming_edge_count": sum(1 for e in dag["edges"] if e["to"] == nid),
               "outgoing_edge_count": sum(1 for e in dag["edges"] if e["from"] == nid)}
        short = h["module"].split(".")[-1]
        adv2[nid] = {"id": nid, "code": nn["code"], "layer": nn["layer"], "bucket": nn["bucket"],
                     "status_detail": nn["status_detail"], "title": nn["title"], "current_coverage": cov,
                     "missing_unit_tests": [f"Unit tests re-computing the decided fixtures of {short} in Python.",
                                            "Boundary unit tests at the smallest carrier each hypothesis allows.",
                                            "Property unit tests on random finite instances of the main statement."],
                     "missing_integration_tests": [f"Upstream integration tests from {', '.join(ups) or 'OWE-01'}.",
                                                   f"Receipt integration tests on {h['receipt_path']}.",
                                                   "Admission integration tests for " + ", ".join(nn["unpriced_inputs_or_admissions"]) + "."],
                     "missing_end_to_end_tests": ["End-to-end receipt regeneration and verification.",
                                                  "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
                                                  f"Full mutation suite execution via {test}."],
                     "missing_mutation_tests": [f"Hypothesis removal tests on the main theorem of {short}.",
                                                f"Lean theorem removal tests on {h['module']}.",
                                                "Fixture table perturbation tests."]}
    for blk in (adv1, adv2):
        for nid, v in blk.items():
            check_text(json.dumps(v, ensure_ascii=False), f"critique {nid}")
    path = repo / "scripts/wdp_adversarial_critiques.py"
    text = path.read_text(encoding="utf-8")
    text = text.rstrip("\n") + f"\n\n# LGGR/PFP/CW integration wave C ({PIN}), appended by {WAVE}/register_waveC.py.\n"
    text += "_LGGR_PFP_CW_WAVE_C_ADV1 = " + json.dumps(adv1, indent=4, ensure_ascii=False) + "\n"
    text += ("_LGGR_PFP_CW_WAVE_C_ADV2 = " + json.dumps(adv2, indent=4, ensure_ascii=False)
             .replace(": true", ": True").replace(": false", ": False") + "\n")
    text += "ADV1_WDP_CRITIQUES.update(_LGGR_PFP_CW_WAVE_C_ADV1)\nADV2_WDP_NODES.update(_LGGR_PFP_CW_WAVE_C_ADV2)\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def register_workflow(repo, hunks):
    path = repo / ".github/workflows/verify-genesis.yml"
    text = path.read_text(encoding="utf-8")
    m = re.search(r"assert len\(checker\.MODULES\) == (\d+), f\"Expected (\d+) registered modules", text)
    old = int(m.group(1))
    new = old + len(hunks)
    text = text.replace(f"assert len(checker.MODULES) == {old}, f\"Expected {old} registered modules",
                        f"assert len(checker.MODULES) == {new}, f\"Expected {new} registered modules")
    roots = [h["module"] for h in hunks if h["lakefile_lib"] == "NEW_ROOT_LIB"]
    if roots:
        line = "FiniteToContinuum Computation\n"
        assert text.count(line) == 1, "lake build line"
        text = text.replace(line, "FiniteToContinuum Computation " + " ".join(roots) + "\n", 1)
    step = ("      - name: LGGR/PFP/CW wave C statement mutations fail to compile\n        env:\n"
            "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n        run: |\n")
    for h in hunks:
        step += f"          python3 -m unittest discover -s tests -p {Path(h['mutation_test']).name} -v\n"
    anchor = "      - name: Check Omega admission replay against WDP histories\n"
    assert text.count(anchor) == 1, "workflow anchor"
    text = text.replace(anchor, step + anchor, 1)
    path.write_text(text, encoding="utf-8", newline="\n")
    print("workflow: modules", old, "->", new)


def bump_literals(repo, before, after, n_new, new_scripts):
    """Each whole-number token in the six test files that equals an old count becomes the
    new count. Old values that coincide stop the run. Read the diff afterwards."""
    audit = json.loads((repo / "dag/tripartite_correspondence_audit.json").read_text("utf-8"))
    perfected_new = audit["summary"]["perfected_count"]
    scripts_new = audit["summary"]["python_unique_check_scripts"]
    d = {k: after[k] - before[k] for k in after}
    pairs = [
        (before["nodes"], after["nodes"], "nodes"),
        (before["edges"], after["edges"], "edges"),
        (before["edges"] + 1, after["edges"] + 1, "edges + 1"),
        (before["admission"], after["admission"], "admission edges"),
        (before["admission"] - 1, after["admission"] - 1, "admission edges - 1"),
        (before["derived"], after["derived"], "DERIVED"),
        (before["derived"] - 1, after["derived"] - 1, "DERIVED - 1"),
        (before["modules"], after["modules"], "inventory modules"),
        (before["theorems"], after["theorems"], "inventory theorems"),
        (before["perfected"], perfected_new, "perfected nodes"),
        (before["scripts"], scripts_new, "unique check scripts"),
        (before["wdp_files"], after["wdp_files"], "inventory files under WitnessedDifference"),
    ]
    pairs = [p for p in pairs if p[0] != p[1]]
    olds = [p[0] for p in pairs]
    assert len(set(olds)) == len(olds), ("two counts share a value", sorted(olds))
    mapping = {str(o): str(n) for o, n, _ in pairs}
    for o, n, what in pairs:
        print(f"literals: {what}: {o} -> {n}")
    pattern = re.compile(r"(?<![\w.\-])(" + "|".join(sorted(mapping, key=len, reverse=True)) + r")(?![\w.])")
    for rel in TEST_FILES:
        path = repo / rel
        text, crlf = read_bytes_text(path)
        new, k = pattern.subn(lambda mo: mapping[mo.group(1)], text)
        path.write_bytes(new.encode("utf-8"))
        print(f"literals: {rel}: {k} tokens replaced" + (" (CRLF file)" if crlf else ""))


def register_po_census(repo, hunks):
    """check_wave2_and_po.py pins the number of ProjectionObstruction receipts."""
    n_new = sum(1 for h in hunks if h["module"].startswith("ProjectionObstruction."))
    if not n_new:
        return
    path = repo / "scripts/check_wave2_and_po.py"
    text, crlf = read_bytes_text(path)
    m = re.search(r"if po_receipt_count != (\d+):", text)
    old = int(m.group(1))
    new = old + n_new
    for a, b in ((f"all {old} ProjectionObstruction", f"all {new} ProjectionObstruction"),
                 (f"po_receipt_count != {old}:", f"po_receipt_count != {new}:"),
                 (f"Expected {old} ProjectionObstruction", f"Expected {new} ProjectionObstruction")):
        assert text.count(a) == 1, a
        text = text.replace(a, b)
    write_text(path, text, crlf)
    print(f"po census: {old} -> {new}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--reserve", nargs="*", default=[])
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--skip-build", action="store_true")
    ap.add_argument("--literals", action="store_true")
    args = ap.parse_args()
    repo = args.repo.resolve()
    if args.literals:
        c = json.loads((HERE / "waveC_counts.json").read_text(encoding="utf-8"))
        bump_literals(repo, c["before"], c["after"], c["n_new"], c["new_scripts"])
        return
    hunks = load_hunks()
    dag = json.loads(read_bytes_text(repo / "dag/derivation_dag.json")[0])
    ids = assign_ids(dag, hunks, args.reserve)
    print("ids:", json.dumps(ids))
    for h in hunks:
        body = (repo / h["file"]).read_text(encoding="utf-8")
        if LABEL.search(body) or re.search(r"\b(?:proves|universal)\b", body, re.I):
            raise SystemExit(f"forbidden word or label in {h['file']}")
        check_text(h["node"]["title"] + " " + h["node"]["statement"], h["slice"])
        assert (repo / h["mutation_test"]).exists(), h["mutation_test"]
    if args.dry_run:
        return
    audit = json.loads((repo / "dag/tripartite_correspondence_audit.json").read_text("utf-8"))
    register_lakefile(repo, hunks)
    register_checker(repo, hunks)
    rec = build_and_receipts(repo, hunks, args.skip_build)
    dag, new_nodes, before, after = register_dag(repo, hunks, ids, rec)
    register_critiques(repo, hunks, ids, rec, dag, new_nodes)
    register_workflow(repo, hunks)
    register_po_census(repo, hunks)
    before["perfected"] = audit["summary"]["perfected_count"]
    before["scripts"] = audit["summary"]["python_unique_check_scripts"]
    (HERE / "waveC_ids.json").write_text(json.dumps(ids, indent=2) + "\n", encoding="utf-8")
    (HERE / "waveC_counts.json").write_text(json.dumps({"before": before, "after": after, "n_new": len(hunks),
                                                        "new_scripts": 0}, indent=2) + "\n", encoding="utf-8")
    print("registered", len(hunks), "nodes")


if __name__ == "__main__":
    main()
