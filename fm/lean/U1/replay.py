"""Replay the U1 checkpoints using the local Lake package and committed receipts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

U1 = Path(__file__).resolve().parent
PACKAGE = U1.parent
AXIOMS = re.compile(r"'([^'\s]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")


def check_hash(data, expected, label):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Source digest differs for {label}")


def run_lean(client):
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=PACKAGE, input=client.encode(),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    output = result.stdout.decode("utf-8").replace("\r\n", "\n")
    if result.returncode:
        raise RuntimeError(output)
    return output


def axiom_reports(output):
    return {name: sorted(a.strip() for a in deps.split(",")) if deps else []
            for name, deps in AXIOMS.findall(output)}


def check_public(module, record, aliases):
    current = aliases.get(module, module)
    source = U1 / (current + ".lean")
    # The signed-off sources used the earlier module names in import lines.
    # Restore only those names for the historical byte check. Lean loads the live source.
    previous = {new.encode(): old.encode() for old, new in aliases.items()}
    raw = source.read_bytes()
    header = re.match(rb"(?:import \w+\r?\n)*", raw)[0]
    reviewed_header = re.sub(rb"(?m)^import (\w+)(?=\r?$)",
                             lambda m: b"import " + previous.get(m[1], m[1]), header)
    reviewed = reviewed_header + raw[len(header):]
    check_hash(reviewed, record["source_sha256"], source.name)
    names = {}
    for row in record["theorems"]:
        name = row["name"]
        if "." not in name:
            name = f"OmegaCodex.U1.{module}.{name}"
        names[name] = row
    commands = "".join(f"#check {name}\n#print axioms {name}\n" for name in names)
    output = run_lean(f"import {current}\n" + commands)
    if axiom_reports(output) != {name: sorted(row["axioms"]) for name, row in names.items()}:
        raise ValueError(f"Public axiom reports differ for {module}")
    # Each #check immediately precedes the axiom report for the same declaration.
    start = 0
    for match in AXIOMS.finditer(output):
        rendered = " ".join(output[start:match.start()].split())
        if rendered != " ".join(names[match[1]]["type"].split()):
            raise ValueError(f"Type differs for {match[1]}: {rendered}")
        start = match.end()
    return len(names)


def check_controls(label, client, digest, expected, also_reported=None):
    check_hash(client.encode(), digest, label)
    reports = axiom_reports(run_lean(client))
    if reports != {**(also_reported or {}), **expected}:
        raise ValueError(f"Independent axiom reports differ for {label}: {reports}")
    print(f"{label}: {len(expected)} independent controls")
    return len(expected)


def main():
    contact_bytes = (U1 / "contact_verification.json").read_bytes()
    contact = json.loads(contact_bytes)
    fixed = json.loads((U1 / "fixed_cue_verification.json").read_bytes())
    program = json.loads((U1 / "program_verification.json").read_bytes())
    check_hash(contact_bytes, fixed["previous_receipt"]["sha256"], "contact_verification.json")
    subprocess.run(["lake", "build", "GenesisFoundations", "GenesisPrototype", "U1ContactChecks", "LegacyU1Imports"],
                   cwd=PACKAGE, check=True)
    public = {**contact["modules"], "FixedCueResponse": fixed["lean"], **program["modules"]}
    aliases = json.loads((PACKAGE / "flat_sources.json").read_bytes())["u1_import_aliases"]
    count = sum(check_public(name, record, aliases) for name, record in public.items())
    controls = 0
    for row in contact["independent_review"]["sources_and_controls"]:
        module = row["module"]
        client = row["lean_source"]
        namespace, = re.findall(r"^namespace ([\w.]+)\s*$", client, re.MULTILINE)
        expected = {namespace + "." + t["name"]: sorted(t["axioms"]) for t in row["controls"]}
        also_reported = {f"OmegaCodex.U1.{module}." + t["name"]: sorted(t["axioms"])
                         for t in public[module]["theorems"]}
        controls += check_controls(row["control_file"], client, row["control_source_sha256"],
                                   expected, also_reported)
    for row in fixed["independent_review"]["document"]["controls"]:
        expected = {name: sorted(deps) for name, deps in row["axioms"].items()}
        controls += check_controls(row["file"], row["lean_source"], row["sha256"], expected)
    row = program["controls"]
    controls += check_controls(row["file"], row["lean_source"], row["sha256"], row["axioms"])
    review = json.loads((U1 / "program_review.json").read_bytes())
    report = review["receipt"]
    recorded = (json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode()
    check_hash(recorded, review["receipt_sha256"], "independent Genesis review receipt")
    if report["exit"] != 0 or report["modules"] != {m: r["source_sha256"] for m, r in program["modules"].items()}:
        raise ValueError("Independent Genesis review belongs to different proof sources")
    check_hash(report["output"].encode(), report["output_sha256"], "independent Genesis review output")
    expected = axiom_reports(report["output"])
    reviewer = {n: deps for n, deps in expected.items() if n.startswith("CosmosOneGenesisReview.")}
    public_axioms = {t["name"]: sorted(t["axioms"]) for mod in program["modules"].values() for t in mod["theorems"]}
    controls += check_controls("JoinedGenesisReview.lean", review["lean_source"], report["review_source_sha256"],
                               reviewer, {n: public_axioms[n] for n in expected.keys() - reviewer.keys()})
    # Both the public names and the present names support either import order.
    for first, second in [("Eschaton", "GenesisPrototype"), ("RelationFoundations", "FourStartingPoints")]:
        for a, b in [(first, second), (second, first)]:
            run_lean(f"import {a}\nimport {b}\nimport FixedCueResponse\n")
    print(f"Verified {count} public theorem types and axiom sets, {controls} independent controls, "
          "and both import orders with current and published names.")


if __name__ == "__main__":
    main()
