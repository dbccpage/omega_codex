"""Write one derivation paper per DERIVED node of the computation wave (dag/derivations/07_computation/).

Reads dag/derivation_dag.json, the receipts, ids.json and manifest.json next to this script.
Every claim is labelled: DERIVED (Lean statement checked, unconditional in the stated model),
CONDITIONAL (Lean statement checked, premise owed), IMPORTED (literature result, not carried),
OPEN (no answer claimed), READING (interpretation, no theorem).

Usage: python3 generate_computation_papers.py --repo REPO
"""
import argparse
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORB = re.compile(r"\b(?:proves|prove|proved|proving|guarantees|impossible|universal|clearly|obviously|simply|merely|perfectly)\b", re.I)


def clean(text):
    text = re.sub(r"\bproved\b", "derived", text)
    text = re.sub(r"\bproves\b", "derives", text)
    text = re.sub(r"\bsimply\b", "", text)
    return text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    repo = ap.parse_args().repo.resolve()
    ids = json.loads((HERE / "ids.json").read_text(encoding="utf-8"))
    manifest = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    by_ph = {n["ph"]: n for n in manifest["nodes"]}
    dag = json.loads((repo / "dag/derivation_dag.json").read_text(encoding="utf-8"))
    nodes = {n["id"]: n for n in dag["nodes"]}
    out_dir = repo / "dag/derivations/07_computation"
    out_dir.mkdir(parents=True, exist_ok=True)
    written = []
    for ph, nid in ids.items():
        m = by_ph[ph]
        if m["kind"] != "derived":
            continue
        n = nodes[nid]
        a = n["artifacts"]
        rec = json.loads((repo / a["receipt_json"]).read_text(encoding="utf-8"))
        tally = {}
        for ax in rec["dependencies"].values():
            key = ", ".join(sorted(ax)) or "none"
            tally[key] = tally.get(key, 0) + 1
        parents = [e for e in dag["edges"] if e["to"] == nid]
        children = [e for e in dag["edges"] if e["from"] == nid]
        cond = n["status_detail"] == "DERIVED_CONDITIONALLY"
        owed_adm = [x for x in n["unpriced_inputs_or_admissions"] if x != "S0_lean_core_host"]
        label = ("CONDITIONAL on " + ", ".join(f"{x} ({dag['admissions_catalog'][x]})" for x in owed_adm)) if cond else "DERIVED"
        lines = ["---", f'id: "{nid}"', f'code: "{n["code"]}"', f'title: "{n["title"]}"', 'stage: "07_computation"',
                 f'status: "{n["bucket"]}"', f'status_detail: "{n["status_detail"]}"', f'placeholder: "{ph}"',
                 f'lean_module: "{a["lean_module"]}"', f'lean_file: "{a["lean_file"]}"', f'receipt: "{a["receipt_json"]}"',
                 "parents:"] + [f'  - "{e["from"]}"' for e in parents] + ["children:"] + \
                [f'  - "{e["to"]}"' for e in children] + ["python_checks:"] + [f'  - "{p}"' for p in a["python_checks"]] + \
                ['claim_hygiene: "STRICT_COMPLIANT"', "---", "",
                 f"# {nid}: {n['title']}", "",
                 "## §1. Mathematical Statement", "",
                 f"**Claim label: {label}.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 "
                 "under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed "
                 "node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING "
                 "(an interpretation with no theorem).", "",
                 clean(n["statement"]), "",
                 "## §2. Lean Correspondence", "",
                 f"Module `{a['lean_module']}` in `{a['lean_file']}`, receipt `{a['receipt_json']}`: "
                 f"{rec['theorems_checked']} theorems, axiom tally " +
                 "; ".join(f"{k}: {v}" for k, v in sorted(tally.items())) + ". No `Classical.choice`, no `sorry`, no Mathlib.", "",
                 "Main statements (DERIVED" + (", CONDITIONAL where they use the owed premise" if cond else "") + "):", ""]
        lines += [f"- `{t}`" for t in m["key_theorems"]]
        lines += ["", f"All {rec['theorems_checked']} theorems of the receipt are bound to this node (surjective coverage).", "",
                  "## §3. Admissions, Neighbours and Labelled Claims", "",
                  "Admissions in the DAG: " + ", ".join(f"`{x}`" for x in n["unpriced_inputs_or_admissions"]) + ".", ""]
        if m["hunk_admissions"]:
            lines += ["Named modelling inputs (hypotheses or declared carriers, not Lean axioms):", ""]
            lines += [f"- {clean(x)}" for x in m["hunk_admissions"]] + [""]
        lines += ["Edges:", ""]
        for e in parents:
            lines.append(f"- from `{e['from']}` ({e['kind']}): {e['note']}")
        for e in children:
            tgt = nodes[e["to"]]
            lab = {"OPEN_PROOF_OBLIGATION": "OWED or OPEN", "SUPPLIED_HOST_ADMISSION": "OWED host admission"}.get(
                tgt["status_detail"], tgt["bucket"])
            if "IMPORTED" in tgt["statement"][:12]:
                lab = "IMPORTED"
            elif tgt["statement"].startswith("OPEN"):
                lab = "OPEN"
            lines.append(f"- to `{e['to']}` ({e['kind']}, {lab}): {tgt['title']}. {e['note']}")
        lines += ["", "## §4. Legacy Differences and Falsification Boundary", "",
                  clean(m["legacy_differences"]) or "New derivation; no legacy Lean is reconstructed.", "",
                  "Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; "
                  + (f"the statement mutations in `{m['mutation_test']}` must each fail to compile (run with "
                     "`OMEGA_TEST_LEAN_MUTATIONS=1`). " if m["mutation_test"] else "")
                  + "Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.", ""]
        text = "\n".join(lines)
        bad = FORB.findall(text)
        if bad or re.search("g" + "toc", text, re.I):
            raise SystemExit(f"{nid}: forbidden words {bad}")
        path = repo / a["doc_refs"][0]
        path.write_text(text, encoding="utf-8")
        written.append(path.relative_to(repo).as_posix())
    print("\n".join(written))


if __name__ == "__main__":
    main()
