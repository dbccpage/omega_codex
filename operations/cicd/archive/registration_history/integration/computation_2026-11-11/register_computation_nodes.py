"""Register the computation wave (atlas/archive/090_computation_complexity_pvnp) in the omega_codex DAG.

Append-only: run once on a tree where none of the wave's ids, modules or files exist yet.
Inputs: manifest.json next to this script (node texts, edges, admissions) and the slice
directory given by --slices (Lean modules, mutation tests, the checks port).
Real ids are assigned at run time from the DAG's next free DER/OWE numbers, skipping
--reserve ids (ids held by open pull requests), so a later rebase re-runs this script
on the new main instead of hand-editing ids.

Steps: copy files; add the Lean library, MODULES and RECEIPTS entries; build and write
receipts; append nodes, edges, lean_inventory, admissions_catalog and bucket counts;
append adversarial critique blocks; update the workflow module count, build list and
mutation step. The generators (tripartite audit, then test gap catalog) and count literals
in tests are run and updated separately (see the wave report).

Usage: python3 register_computation_nodes.py --repo REPO --slices DIR [--reserve DER-173 ...] [--dry-run]
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORB = re.compile(r"\b(?:proves|prove|proved|proving|guarantees|mathematically verifies|fundamentally|true intelligence|"
                  r"impossible|universal|flawless|perfectly|clearly|obviously|simply|merely|weaponized|metaphysics|"
                  r"ontology|philosophy|philosophical)\b", re.I)
LABEL = re.compile("g" + "toc", re.I)  # the label that must never appear
WAVE = "research/integration/computation_2026-11-11"


def snake(name):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()


def read_dag(path):
    raw = path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    crlf = b"\r\n" in raw
    return data, crlf


def write_text(path, text, crlf):
    if crlf:
        text = text.replace("\r\n", "\n").replace("\n", "\r\n")
    path.write_bytes(text.encode("utf-8"))


def assign_ids(dag, manifest, reserve):
    used = {n["id"] for n in dag["nodes"]} | set(reserve)
    nxt = {p: max(int(i[4:]) for i in used if i.startswith(p + "-")) + 1 for p in ("DER", "OWE")}
    ids = {}
    for n in manifest["nodes"]:
        p = "DER" if n["kind"] == "derived" else "OWE"
        while f"{p}-{nxt[p]}" in used:
            nxt[p] += 1
        ids[n["ph"]] = f"{p}-{nxt[p]}"
        used.add(ids[n["ph"]])
        nxt[p] += 1
    return ids


def subst(text, ids):
    return re.sub(r"\{([CO]\d\d[A-Z]?)\}", lambda m: ids[m.group(1)], text)


def check_text(text, ctx):
    m = FORB.search(text)
    if m:
        raise SystemExit(f"forbidden word {m.group(0)!r} in {ctx}")
    if LABEL.search(text):
        raise SystemExit(f"forbidden label in {ctx}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--slices", type=Path, required=True)
    ap.add_argument("--reserve", nargs="*", default=[])
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--skip-build", action="store_true")
    args = ap.parse_args()
    repo, sl = args.repo.resolve(), args.slices.resolve()
    manifest = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    dag_path = repo / "dag/derivation_dag.json"
    dag, dag_crlf = read_dag(dag_path)
    ids = assign_ids(dag, manifest, args.reserve)
    print("ids:", json.dumps(ids))
    derived = [n for n in manifest["nodes"] if n["kind"] == "derived"]
    owed = [n for n in manifest["nodes"] if n["kind"] == "owed"]
    for n in manifest["nodes"]:
        for k in ("title", "statement"):
            check_text(subst(n[k], ids), f"{n['ph']}.{k}")
    if args.dry_run:
        return

    # 1. files
    (repo / "lean4/Computation").mkdir(exist_ok=True)
    for n in derived:
        src = sl / n["src"]
        dst = repo / n["file"]
        if dst.exists():
            raise SystemExit(f"{dst} exists; this script is append-only")
        body = src.read_text(encoding="utf-8")
        if LABEL.search(body) or re.search(r"\b(?:proves|universal)\b", body, re.I):
            raise SystemExit(f"forbidden word or label in {n['file']}")
        shutil.copyfile(src, dst)
        if n["mutation_test"]:
            shutil.copyfile(sl / n["mutation_test_src"], repo / n["mutation_test"])
    for rel_src, rel_dst in (("C11/check_complexity_small_instances.py", "scripts/check_complexity_small_instances.py"),
                             ("C11/test_complexity_small_instances.py", "tests/test_complexity_small_instances.py")):
        shutil.copyfile(sl / rel_src, repo / rel_dst)

    # 2. lakefile
    lake = repo / "lakefile.toml"
    text = lake.read_text(encoding="utf-8")
    roots = ",\n".join(f'  "{n["module"]}"' for n in derived)
    text = text.replace('  "ReportGroundedImprovement"\n]',
                        '  "ReportGroundedImprovement",\n  # Computation wave (atlas/archive/090_computation_complexity_pvnp, TFQM@fdf9bbd6); core only, no Mathlib.\n  "Computation"\n]', 1)
    text = text.rstrip("\n") + ("\n\n# Computation wave (atlas/archive/090_computation_complexity_pvnp, TFQM@fdf9bbd6); core only, no Mathlib.\n"
                                "[[lean_lib]]\nname = \"Computation\"\nsrcDir = \"lean4\"\nroots = [\n" + roots + "\n]\n")
    lake.write_text(text, encoding="utf-8")

    # 3. checker registry
    chk = repo / "scripts/check_primitive_difference.py"
    text = chk.read_text(encoding="utf-8")
    mod_entries, rec_entries, receipts = "", "", {}
    for n in derived:
        src = (repo / n["file"]).read_text(encoding="utf-8")
        imports = tuple(x for line in re.findall(r"^import\s+([^\r\n]+)", src, re.M) for x in line.split())
        ns = "OmegaCodex." + n["module"] + "."
        mod_entries += (f'    "{n["module"]}": {{\n        "namespace": "{ns}",\n'
                        f'        "allowed_axioms": {{"propext", "Quot.sound"}},\n'
                        f'        "imports": {repr(imports) if imports else "()"},\n    }},\n')
        receipts[n["module"]] = f"docs/computation_{snake(n['module'].split('.')[-1])}_verification.json"
        rec_entries += f'    "{n["module"]}": "{receipts[n["module"]]}",\n'
    i = text.index("\n}\n\n\nRECEIPTS = {")
    text = text[:i + 1] + mod_entries + text[i + 1:]
    j = text.index("RECEIPTS = {")
    k = text.index("\n}\n", j)
    text = text[:k + 1] + rec_entries + text[k + 1:]
    chk.write_text(text, encoding="utf-8")

    # 4. build and receipts
    if not args.skip_build:
        subprocess.run(["lake", "build", "Computation"], cwd=repo, check=True)
    for n in derived:
        out = repo / receipts[n["module"]]
        subprocess.run([sys.executable, "scripts/check_primitive_difference.py", "--module", n["module"],
                        "--receipt", str(out)], cwd=repo, check=True, stdout=subprocess.DEVNULL)
    rec = {m: json.loads((repo / p).read_text(encoding="utf-8")) for m, p in receipts.items()}

    # 5. DAG
    node_by_id = {x["id"]: x for x in dag["nodes"]}
    new_nodes, new_edges = [], []
    doc_report = f"{WAVE}/REPORT.md"
    for n in derived:
        nid = ids[n["ph"]]
        r = rec[n["module"]]
        thms = list(r["dependencies"].keys())
        paper = f"dag/derivations/07_computation/{nid.lower().replace('-', '_')}_{snake(n['module'].split('.')[-1])}.md"
        new_nodes.append({
            "id": nid, "code": n["code"], "bucket": "DERIVED", "status_detail": n["status_detail"],
            "layer": manifest["layer_derived"], "title": subst(n["title"], ids), "statement": subst(n["statement"], ids),
            "research_map_refs": n["research_map_refs"], "unpriced_inputs_or_admissions": n["admissions"],
            "defines_admissions": [],
            "artifacts": {"lean_file": n["file"], "lean_module": n["module"], "receipt_json": receipts[n["module"]],
                          "lean_theorems": thms,
                          "python_checks": ["scripts/check_primitive_difference.py"]
                          + ([n["mutation_test"]] if n["mutation_test"] else []) + n["python_extra"],
                          "doc_refs": [paper, doc_report]}})
        dag["lean_inventory"].append({"module": n["module"], "source": n["file"], "receipt": receipts[n["module"]],
                                      "theorems_checked": r["theorems_checked"],
                                      "allowed_axioms": sorted(r["allowed_axioms"])})
        for up, kind, note in n["upstream"]:
            new_edges.append({"from": subst(up, ids), "to": nid, "kind": kind, "note": note})
    for n in owed:
        nid = ids[n["ph"]]
        new_nodes.append({
            "id": nid, "code": n["code"], "bucket": "OWED", "status_detail": n["status_detail"],
            "layer": manifest["layer_owed"], "title": subst(n["title"], ids), "statement": subst(n["statement"], ids),
            "research_map_refs": n["research_map_refs"], "unpriced_inputs_or_admissions": n["admissions"],
            "defines_admissions": n["defines"],
            "artifacts": {"lean_file": None, "lean_module": None, "receipt_json": None, "lean_theorems": [],
                          "python_checks": [], "doc_refs": [doc_report]}})
        for adm in n["defines"]:
            if adm in dag["admissions_catalog"]:
                raise SystemExit(f"admission {adm} already defined")
            dag["admissions_catalog"][adm] = nid
        for src, note in n["motivated_by"]:
            new_edges.append({"from": subst(src, ids), "to": nid, "kind": "motivates_bridge", "note": note})
    catalog = dag["admissions_catalog"]
    for nn in new_nodes:
        provs = []
        for adm in nn["unpriced_inputs_or_admissions"]:
            p = catalog[adm]
            if p != nn["id"] and p not in provs:
                provs.append(p)
        for p in provs:
            adms = [a for a in nn["unpriced_inputs_or_admissions"] if catalog[a] == p]
            new_edges.insert(0, {"from": p, "to": nn["id"], "kind": "requires_admission",
                                 "note": f"{nn['id']} names {', '.join(adms)}, provided by {p}."})
    for e in new_edges:
        check_text(e["note"], f"edge {e['from']}->{e['to']}")
    dag["nodes"].extend(new_nodes)
    dag["edges"].extend(new_edges)
    dag["buckets"]["DERIVED"]["count"] += len(derived)
    dag["buckets"]["OWED"]["count"] += len(owed)
    write_text(dag_path, json.dumps(dag, indent=2, ensure_ascii=False) + "\n", dag_crlf)

    # 6. adversarial critique blocks
    incoming = {nn["id"]: sum(1 for e in dag["edges"] if e["to"] == nn["id"]) for nn in new_nodes}
    outgoing = {nn["id"]: sum(1 for e in dag["edges"] if e["from"] == nn["id"]) for nn in new_nodes}
    adv1, adv2 = {}, {}
    by_ph = {ids[n["ph"]]: n for n in manifest["nodes"]}
    for nn in new_nodes:
        nid, n = nn["id"], by_ph[nn["id"]]
        ups = [e["from"] for e in dag["edges"] if e["to"] == nid and e["kind"] == "derives"]
        if nn["bucket"] == "DERIVED":
            r = rec[n["module"]]
            tally = {}
            for ax in r["dependencies"].values():
                key = "{" + ", ".join(sorted(ax)) + "}" if ax else "{}"
                tally[key] = tally.get(key, 0) + 1
            test = n["mutation_test"]
            adv1[nid] = {
                "soundness": (f"Verified across {r['theorems_checked']} Lean theorems in {n['module']} under propext and "
                              f"Quot.sound, no Classical.choice (axiom tally {json.dumps(tally)}). Main statements: "
                              f"{', '.join(n['key_theorems'][:8])}. Independent adversarial review; its findings were "
                              f"fixed in the slice or recorded in the wave report."),
                "prose_vs_code": ("Node statement follows the module docstring. Restatements against the legacy source: "
                                  + (n["legacy_differences"][:1200] or "new derivation, no legacy Lean.")),
                "boundaries_assumptions": ("Admissions: " + ", ".join(n["admissions"]) + ". Named modelling inputs: "
                                           + "; ".join(n["hunk_admissions"][:6] or ["see module docstring"]) + "."),
                "missing_unit": f"Unit: (1) Python recomputation of the decided fixtures of {n['module']}; (2) boundary instances at the smallest carrier each hypothesis allows.",
                "missing_integration": "Integration: Seam test connecting " + (", ".join(ups) or "OWE-01") + f" to {nid}.",
                "missing_e2e": f"End-to-End: Receipt regeneration plus DAG validation run covering {nn['artifacts']['receipt_json']}.",
                "missing_mutation": (f"Mutation: Extend the statement mutants in {test} with mutants that drop each remaining hypothesis in turn."
                                     if test else f"Mutation: Add statement mutants for {n['module']}."),
            }
            cov = {"lean_theorems_count": r["theorems_checked"], "python_checks": nn["artifacts"]["python_checks"],
                   "standalone_python_mechanization": True, "meta_validation_only": False}
            mu = [f"Unit tests re-computing the decided fixtures of {n['module'].split('.')[-1]} in Python.",
                  "Boundary unit tests at the smallest carrier each hypothesis allows.",
                  "Property unit tests on random finite instances of the main statement."]
            mi = [f"Upstream integration tests from {', '.join(ups) or 'OWE-01'}.",
                  f"Receipt integration tests on {nn['artifacts']['receipt_json']}.",
                  "Admission integration tests for " + ", ".join(n["admissions"]) + "."]
            me = ["End-to-end receipt regeneration and verification.",
                  "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
                  f"Full mutation suite execution via {test}." if test else "Full receipt census execution."]
            mm = [f"Hypothesis removal tests on the main theorem of {n['module'].split('.')[-1]}.",
                  f"Lean theorem removal tests on {n['module']}.", "Fixture table perturbation tests."]
        else:
            adm = n["admissions"][0]
            src_ids = [e["from"] for e in dag["edges"] if e["to"] == nid]
            adv1[nid] = {
                "soundness": f"Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: {', '.join(n['admissions'])} stays a named admission until the discharge condition is met.",
                "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from " + (", ".join(src_ids) or "no node") + ".",
                "boundaries_assumptions": "Admissions: " + ", ".join(n["admissions"]) + ". Discharge as stated in the node.",
                "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
                "missing_integration": "Integration: Seam test from " + (", ".join(src_ids) or "the carried neighbours") + f" to {nid} confirming that the carried statements named in the node exist in their receipts.",
                "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
                "missing_mutation": f"Mutation: Reclassify {nid} as DERIVED without Lean theorems; verify DAG validation fails closed.",
            }
            cov = {"lean_theorems_count": 0, "python_checks": [], "standalone_python_mechanization": False,
                   "meta_validation_only": False}
            mu = ["Unit tests of the owed statement at its smallest instance.",
                  "Boundary unit tests on the carried neighbours the statement cites.",
                  "Counterexample unit tests searching small instances for a countermodel."]
            mi = [f"Integration tests that {nid} is registered in admissions_catalog under {adm}.",
                  "Upstream integration tests from " + (", ".join(src_ids) or "the carried neighbours") + ".",
                  "Tripartite audit integration tests that the node is classified NON_PERFECTED."]
            me = ["End-to-end ledger audit tracing the item from its atlas source to the node.",
                  "DAG validation end-to-end tests with the node present.",
                  "Ledger consistency end-to-end tests between the node and the wave report OWED table."]
            mm = [f"Admission catalog mutation tests deleting {adm}.",
                  "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
                  f"Status mutation tests marking {nid} DERIVED without Lean formalization."]
        cov["incoming_edge_count"] = incoming[nid]
        cov["outgoing_edge_count"] = outgoing[nid]
        adv2[nid] = {"id": nid, "code": nn["code"], "layer": nn["layer"], "bucket": nn["bucket"],
                     "status_detail": nn["status_detail"], "title": nn["title"], "current_coverage": cov,
                     "missing_unit_tests": mu, "missing_integration_tests": mi, "missing_end_to_end_tests": me,
                     "missing_mutation_tests": mm}
    for blk in (adv1, adv2):
        for nid, v in blk.items():
            check_text(json.dumps(v, ensure_ascii=False), f"critique {nid}")
    crit = repo / "scripts/wdp_adversarial_critiques.py"
    text = crit.read_text(encoding="utf-8")
    text = text.rstrip("\n") + "\n\n# Computation wave (atlas/archive/090_computation_complexity_pvnp), appended by " + WAVE + "/register_computation_nodes.py.\n"
    text += "_COMPUTATION_WAVE_ADV1 = " + json.dumps(adv1, indent=4, ensure_ascii=False) + "\n"
    text += "_COMPUTATION_WAVE_ADV2 = " + json.dumps(adv2, indent=4, ensure_ascii=False).replace(": true", ": True").replace(": false", ": False") + "\n"
    text += "ADV1_WDP_CRITIQUES.update(_COMPUTATION_WAVE_ADV1)\nADV2_WDP_NODES.update(_COMPUTATION_WAVE_ADV2)\n"
    crit.write_text(text, encoding="utf-8")

    # 7. workflow
    wf = repo / ".github/workflows/verify-genesis.yml"
    text = wf.read_text(encoding="utf-8")
    m = re.search(r"assert len\(checker\.MODULES\) == (\d+), f\"Expected (\d+) registered modules", text)
    old = int(m.group(1))
    new = old + len(derived)
    text = text.replace(f"assert len(checker.MODULES) == {old}, f\"Expected {old} registered modules",
                        f"assert len(checker.MODULES) == {new}, f\"Expected {new} registered modules")
    text = text.replace("InterpreterVerdict ReportGroundedImprovement\n", "InterpreterVerdict ReportGroundedImprovement Computation\n", 1)
    # The mutation campaign runs in its own job, apart from the fast theorem and receipt checks,
    # and only on manual dispatch or on pushes to main, to keep pull-request runs short.
    head = text.index("  primitive-difference:\n")
    setup_end = text.index("      - name: Check every theorem and its axiom dependencies\n", head)
    setup = text[head:setup_end].replace("  primitive-difference:\n", "", 1)
    setup = re.sub(r"    timeout-minutes: \d+\n", "", setup, count=1)
    setup = re.sub(r"    runs-on: [^\n]*\n", "", setup, count=1)
    fast = ("      - name: Computation wave small-instance checks\n        run: |\n"
            "          python3 scripts/check_complexity_small_instances.py\n"
            "          python3 -m unittest discover -s tests -p test_complexity_small_instances.py -v\n")
    anchor = "      - name: Check Omega admission replay against WDP histories\n"
    if anchor not in text:
        raise SystemExit("workflow anchor missing")
    text = text.replace(anchor, fast + anchor, 1)
    job = ("\n  computation-mutations:\n"
           "    # Full statement-mutation campaign of the computation wave (OMEGA_MUTATION_TIMEOUT seconds per\n"
           "    # mutant; a timeout is reported INCONCLUSIVE and fails the step, it is never counted as killed).\n"
           "    if: github.event_name == 'workflow_dispatch' || (github.event_name == 'push' && github.ref == 'refs/heads/main')\n"
           "    runs-on: ubuntu-latest\n    timeout-minutes: 40\n" + setup +
           "      - name: Computation wave statement mutations fail to compile\n        env:\n"
           "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n          OMEGA_MUTATION_TIMEOUT: \"300\"\n        run: |\n")
    for n in derived:
        if n["mutation_test"]:
            job += f"          python3 -m unittest discover -s tests -p {Path(n['mutation_test']).name} -v\n"
    job += ("          python3 scripts/check_complexity_small_instances.py\n"
            "          python3 -m unittest discover -s tests -p test_complexity_small_instances.py -v\n")
    text = text.rstrip("\n") + "\n" + job
    wf.write_text(text, encoding="utf-8")
    (HERE / "ids.json").write_text(json.dumps(ids, indent=2) + "\n", encoding="utf-8")
    print("registered", len(derived), "derived and", len(owed), "owed nodes; modules", old, "->", new)


if __name__ == "__main__":
    main()
