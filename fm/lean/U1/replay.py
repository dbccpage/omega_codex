"""Replay the U1 checkpoints using the local Lake package and committed receipts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

U1 = Path(__file__).resolve().parent
PACKAGE = U1.parent
AXIOMS = re.compile(r"'([^'\s]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")


def check_hash(data, expected, label):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Source digest differs for {label}")


def check_bypass_enumeration(record):
    source = record["python_source"].encode("utf-8")
    check_hash(source, record["source_sha256"], "bypass-contact enumeration")
    # Run only the reviewed enumerator, even if a receipt changes both source and digest.
    check_hash(source, "6a25b3b8c2ffc50e0512f58ac899ed5b2b30e64765d03e329e9130ceb5229066",
               "reviewed bypass-contact enumeration")
    output = subprocess.check_output([sys.executable, "-I", "-S", "-"], input=source)
    actual = json.loads(output)
    expected = record["result"]
    # JSON comparison keeps integer counts distinct from Python-equal floats and Booleans.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"Bypass-contact counts differ: expected {expected}, observed {actual}")
    totals = actual["totals"]
    print(f"Bypass contact: {actual['queries']} queries, {totals['examined']} rows examined, "
          f"{totals['on_terms']} on terms, {totals['reader_accepts']} accepted.", flush=True)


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
    if current == "ContextReadings":
        # The reviewed header used the full module that now imports the four U1 declarations.
        previous[b"UnaryDescent"] = b"ObsDescent"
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


def check_controls(label, client, digest, expected, also_reported=None, role="independent"):
    check_hash(client.encode(), digest, label)
    reports = axiom_reports(run_lean(client))
    if reports != {**(also_reported or {}), **expected}:
        raise ValueError(f"Independent axiom reports differ for {label}: {reports}")
    print(f"{label}: {len(expected)} {role} controls")
    return len(expected)


def check_descent_use(manifest):
    """Trace every declaration of the U1 clients, excluding the new provider itself."""
    roots = sorted(Path(p).stem for p in manifest["roots"]["u1"] if p != "U1/UnaryDescent.lean")
    libs = tomllib.loads((PACKAGE / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"]
    modules = sorted({m for lib in libs for m in lib.get("roots", [lib["name"]])})
    imports = "".join(f"import {m}\n" for m in [*roots, "Apartness", "ObsDescent", "Lean"])
    client = """open Lean Elab Command
private def refs (e : Expr) : NameSet := runST fun s => do
  let seen : ST.Ref s NameSet ← ST.mkRef ({} : NameSet)
  e.forEach (ω := s) (m := ST s) fun node => do
    match node with
    | .const n _ | .proj n _ _ => seen.modify (·.insert n)
    | _ => pure ()
  seen.get

private def deps (ci : ConstantInfo) : NameSet := Id.run do
  let mut names := refs ci.type
  if let some value := ci.value? true then names := names ++ refs value
  match ci with
  | .inductInfo family => names := names ++ .ofList family.ctors
  | .recInfo recursor =>
    for rule in recursor.rules do names := (names.insert rule.ctor) ++ refs rule.rhs
  | _ => pure ()
  return names

run_cmd do
  let env ← getEnv
  let owner (n : Name) := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let clients : Std.HashSet String := .ofList (CLIENTS.splitOn " ")
  let project : Std.HashSet String := .ofList (PROJECT.splitOn " ")
  let mut todo := #[]
  for (n, _) in env.constants.toList do
    let some m := owner n | continue
    if clients.contains m.toString then todo := todo.push n
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some m := owner n | continue
    unless project.contains m.toString do continue
    if [`UnaryDescent, `ObsDescent, `Apartness].contains m then found := found.insert n
    let some ci := env.find? n | throwError "missing declaration {n}"
    todo := todo ++ (deps ci).toList.toArray
  let expected := [``ObsDescent.ClassConstant, ``ObsDescent.descend,
                   ``ObsDescent.descend_exists_iff, ``ObsDescent.descend_unique]
  unless found.toList.length == expected.length && expected.all (fun n =>
      found.contains n && owner n == some `UnaryDescent) do
    throwError "changed U1 source use: {found.toList}"
"""
    run_lean(imports + client.replace("CLIENTS", json.dumps(" ".join(roots))).replace("PROJECT", json.dumps(" ".join(modules))))


def main():
    contact_bytes = (U1 / "contact_verification.json").read_bytes()
    contact = json.loads(contact_bytes)
    fixed_bytes = (U1 / "fixed_cue_verification.json").read_bytes()
    fixed = json.loads(fixed_bytes)
    bypass = json.loads((U1 / "bypass_contact_verification.json").read_bytes())
    check_hash(fixed_bytes, bypass["previous_receipt"]["sha256"], "fixed_cue_verification.json")
    check_bypass_enumeration(bypass["finite_check"])
    program = json.loads((U1 / "program_verification.json").read_bytes())
    check_hash(contact_bytes, fixed["previous_receipt"]["sha256"], "contact_verification.json")
    subprocess.run(["lake", "build", "GenesisFoundations", "GenesisPrototype", "U1ContactChecks", "LegacyU1Imports",
                    "+Apartness", "+ObsDescent"],
                   cwd=PACKAGE, check=True)
    public = {**contact["modules"], "FixedCueResponse": fixed["lean"], "BypassContact": bypass["lean"], **program["modules"]}
    manifest = json.loads((PACKAGE / "flat_sources.json").read_bytes())
    aliases = manifest["u1_import_aliases"]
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
    for row in fixed["independent_review"]["document"]["controls"] + bypass["independent_review"]["controls"]:
        expected = {name: sorted(deps) for name, deps in row["axioms"].items()}
        controls += check_controls(row["file"], row["lean_source"], row["sha256"], expected)
    extra = bypass["supplemental_controls"]
    supplemental = check_controls(extra["file"], extra["lean_source"], extra["sha256"], extra["axioms"],
                                  role="supplemental")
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
    check_descent_use(manifest)
    # The published modules still provide both the migrated results and their other proofs.
    run_lean("""import Apartness
import ObsDescent
open DiffInterface ObsDescent
#check Apartness.indist_equivalence
#check Apartness.symm_without_cotrans_breaks_trans
#check descend_mk
#check descend_unique
example : ∃ g : ObsQuotient collapseAllObs → Bool,
    ∀ x, g (ObsQuotient.mk collapseAllObs x) = true :=
  (descend_exists_iff collapseAllObs (fun _ => true)).2 (fun _ _ _ => rfl)
example : ¬ ∃ g : ObsQuotient collapseAllObs → Bool,
    ∀ x, g (ObsQuotient.mk collapseAllObs x) = x :=
  collapseAllObs_no_view_descend
""")
    # Both the public names and the present names support either import order.
    for first, second in [("Eschaton", "GenesisPrototype"), ("RelationFoundations", "FourStartingPoints")]:
        for a, b in [(first, second), (second, first)]:
            run_lean(f"import {a}\nimport {b}\nimport BypassContact\n")
    print(f"Verified {count} public theorem types and axiom sets, {controls} independent controls, "
          f"{supplemental} supplemental controls, and both import orders with current and published names.")


if __name__ == "__main__":
    main()
