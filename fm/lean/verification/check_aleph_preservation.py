"""Check the retired Discovery estate against numbered owners, ledgers, and blobs.

Run from any directory. --emit-lean writes a separate Lean audit to stdout.
This source check does not establish elaboration or axiom dependencies.
--check-history verifies the baseline blobs and the 78-file baseline tree.
"""
import argparse
import csv
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALEPH = HERE.parent / "Aleph"
ROOT = ALEPH.parents[2]
BASELINE = "c3e0477ac3a64f4fbc1470731a8cd021aca1bf06"
CROSSWALK = HERE / "aleph_discovery_crosswalk.tsv"
DISPOSITION = HERE / "aleph_discovery_disposition.tsv"
COGOPS_LEDGER = HERE / "cogops" / "CLAIM_LEDGER.tsv"
PO_LEDGER = HERE / "projection_obstruction" / "CLAIM_LEDGER.tsv"
PO_AUDIT = HERE / "projection_obstruction" / "fidelity_audit.tsv"
PFP_LEDGER = HERE / "pfp" / "CLAIM_LEDGER.tsv"
COGNITIVE_HOMES = (
    "fm/lean/Aleph/0.2.4.10.0.AdaptiveQueries.lean",
    "fm/lean/Aleph/0.2.4.11.0.ObserverCompletion.lean",
    "fm/lean/Aleph/0.2.4.12.0.CheckedArchive.lean",
    "fm/lean/Aleph/0.2.4.13.0.FinitePrefixBudget.lean",
    "fm/lean/Aleph/0.2.4.14.0.JointReportStopping.lean",
    "fm/lean/Aleph/0.2.4.15.0.LatencyEndpoints.lean",
    "fm/lean/Aleph/0.2.4.16.0.ReportFibers.lean",
    "fm/lean/Aleph/0.2.4.17.0.SharedReportRanking.lean",
    "fm/lean/Aleph/0.2.4.18.0.WholeFiberAcceptance.lean",
    "fm/lean/Aleph/0.2.4.19.0.BoundedLoss.lean",
    "fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean",
    "fm/lean/Aleph/0.4.1.13.6.FiniteSupportGluing.lean",
    "fm/lean/Aleph/0.4.1.13.7.CapBoundedElimination.lean",
    "fm/lean/Aleph/0.4.1.13.8.ContextGraphBoundary.lean",
    "fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean",
    "fm/lean/Aleph/0.6.4.2.3.Paper003Bell.lean",
    "fm/lean/Aleph/0.6.4.2.4.DeficiencyLp.lean",
    "fm/lean/Aleph/0.6.4.2.5.FiberMinimax.lean",
    "fm/lean/Aleph/0.6.4.3.0.BenchmarkWarrant.lean",
)
COGNITIVE_LEGACY = {
    "fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean": "fm/lean/Aleph/0.2.4.10.0.AdaptiveQueries.lean",
    "fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean": "fm/lean/Aleph/0.2.4.11.0.ObserverCompletion.lean",
    "fm/lean/Math/CognitiveWarfare/Source/CheckedArchive.lean": "fm/lean/Aleph/0.2.4.12.0.CheckedArchive.lean",
    "fm/lean/Math/CognitiveWarfare/Source/FinitePrefixBudget.lean": "fm/lean/Aleph/0.2.4.13.0.FinitePrefixBudget.lean",
    "fm/lean/Math/CognitiveWarfare/Source/JointReportStopping.lean": "fm/lean/Aleph/0.2.4.14.0.JointReportStopping.lean",
    "fm/lean/Math/CognitiveWarfare/Source/LatencyEndpoints.lean": "fm/lean/Aleph/0.2.4.15.0.LatencyEndpoints.lean",
    "fm/lean/Math/CognitiveWarfare/Source/ReportFibers.lean": "fm/lean/Aleph/0.2.4.16.0.ReportFibers.lean",
    "fm/lean/Math/CognitiveWarfare/Source/SharedReportRanking.lean": "fm/lean/Aleph/0.2.4.17.0.SharedReportRanking.lean",
    "fm/lean/Math/CognitiveWarfare/Source/WholeFiberAcceptance.lean": "fm/lean/Aleph/0.2.4.18.0.WholeFiberAcceptance.lean",
    "fm/lean/Math/CognitiveWarfare/Source/BoundedLoss.lean": "fm/lean/Aleph/0.2.4.19.0.BoundedLoss.lean",
    "fm/lean/Math/CognitiveWarfare/CochainBoundary.lean": "fm/lean/Aleph/0.4.1.13.10.CochainBoundary.lean",
    "fm/lean/Math/CognitiveWarfare/Source/FiniteSupportGluing.lean": "fm/lean/Aleph/0.4.1.13.6.FiniteSupportGluing.lean",
    "fm/lean/Math/CognitiveWarfare/Source/CapBoundedElimination.lean": "fm/lean/Aleph/0.4.1.13.7.CapBoundedElimination.lean",
    "fm/lean/Math/CognitiveWarfare/Source/ContextGraphBoundary.lean": "fm/lean/Aleph/0.4.1.13.8.ContextGraphBoundary.lean",
    "fm/lean/Math/CognitiveWarfare/Source/PairwiseGlobalObstruction.lean": "fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean",
    "fm/lean/Math/CognitiveWarfare/Paper003Bell.lean": "fm/lean/Aleph/0.6.4.2.3.Paper003Bell.lean",
    "fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean": "fm/lean/Aleph/0.6.4.2.4.DeficiencyLp.lean",
    "fm/lean/Math/CognitiveWarfare/Source/FiberMinimax.lean": "fm/lean/Aleph/0.6.4.2.5.FiberMinimax.lean",
    "fm/lean/Math/CognitiveWarfare/BenchmarkWarrant.lean": "fm/lean/Aleph/0.6.4.3.0.BenchmarkWarrant.lean",
}
sys.path.insert(0, str(ALEPH / "Education"))
import build_aleph_dag as dag
sys.path.insert(0, str(HERE / "pfp" / "controls"))
import validate_claim_ledger as pfp


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_tsv(path, key, size):
    with path.open(encoding="utf-8", newline="") as handle:
        data = list(csv.DictReader(handle, delimiter="\t", strict=True))
    require(len(data) == size, f"{path}: expected {size} rows, got {len(data)}")
    require(all(None not in r and None not in r.values() for r in data), f"{path}: malformed TSV")
    ids = {tuple(r[k] for k in key) for r in data}
    require(len(ids) == size and all(all(t) for t in ids), f"{path}: missing or duplicate IDs")
    return data


def declarations(path):
    return declarations_from_text(path.read_text(encoding="utf-8"), path)


def declarations_from_text(source, path):
    text = dag.blank_noncode(source)
    spaces = re.findall(r"^namespace\s+(\S+)", text, re.M)
    # A short nested namespace is not a second module namespace.
    dotted = [name for name in spaces if "." in name]
    require(len(spaces) == 1 or len(dotted) == 1, f"{path}: review namespace handling")
    spaces = dotted or spaces
    public = [d for d in dag.parse_declarations(text) if d["visibility"] == "public"]
    names = {d["name"]: d["kind"] for d in public}
    require(len(names) == len(public), f"{path}: duplicate names")
    return spaces[0], names


def git_blob(spec):
    try:
        blob = subprocess.check_output(
            ["git", "rev-parse", "--verify", spec], cwd=ROOT, text=True
        ).strip()
        source = subprocess.check_output(
            ["git", "cat-file", "blob", blob], cwd=ROOT, encoding="utf-8"
        )
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"Historical source unavailable: {spec}") from exc
    return blob, source


def check_history(row, ns, decls):
    legacy = f"fm/lean/Aleph/Discovery/{row['legacy'].replace(chr(92), '/')}"
    spec = f"{BASELINE}:{legacy}"
    blob, source = git_blob(spec)
    require(blob == row["source_blob"], f"wrong historical blob for {legacy}")
    old_ns, old_decls = declarations_from_text(source, legacy)
    require(old_ns == ns, f"historical namespace changed for {legacy}")
    missing = {name: kind for name, kind in old_decls.items() if decls.get(name) != kind}
    require(not missing, f"lost or changed declaration kinds in {legacy}: {missing}")
    return len(old_decls), len(set(decls) - set(old_decls))


def check_cognitive_homes():
    """Each agreed CognitiveWarfare body has one numbered Aleph home."""
    require(len(COGNITIVE_HOMES) == len(set(COGNITIVE_HOMES)) == 19,
            "CognitiveWarfare home list is not 19 unique paths")
    require(set(COGNITIVE_LEGACY.values()) == set(COGNITIVE_HOMES)
            and len(COGNITIVE_LEGACY) == len(COGNITIVE_HOMES),
            "CognitiveWarfare legacy-to-home mapping is not bijective")
    aggregate = dag.scan_file(dag.AGGREGATE, {})["imports"]
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    libs = {lib["name"]: lib for lib in config["lean_lib"]}
    source_lib = libs["CognitiveWarfareAlephSources"]
    require(source_lib["srcDir"] == "fm/lean", "wrong Lake source root")
    for rel in COGNITIVE_HOMES:
        path = ROOT / rel
        require(path.is_file(), f"missing CognitiveWarfare home {rel}")
        code = dag.blank_noncode(path.read_text(encoding="utf-8"))
        require(re.search(r"^namespace\s+\S+", code, re.M)
                and dag.parse_declarations(code),
                f"CognitiveWarfare home has no declarations: {rel}")
        module = f"Aleph.«{path.stem}»"
        require(aggregate.count(module) == 1, f"aggregate import count for {path.stem}")
        require(source_lib["roots"].count(module) == 1,
                f"Lake root count for {module}")
    observer = ALEPH / "0.2.4.11.0.ObserverCompletion.lean"
    require("Aleph.«0.2.4.10.0.AdaptiveQueries»" in dag.scan_file(observer, {})["imports"],
            "ObserverCompletion does not import its AdaptiveQueries owner")
    legacy = ROOT / "fm/lean/Math/CognitiveWarfare"
    if legacy.exists():
        for path in legacy.rglob("*.lean"):
            rel = path.relative_to(ROOT).as_posix()
            require(rel in COGNITIVE_LEGACY, f"unmapped legacy file {rel}")
            target = Path(COGNITIVE_LEGACY[rel]).stem
            code = dag.blank_noncode(path.read_text(encoding="utf-8")).strip()
            require(code == f"import Aleph.«{target}»",
                    f"wrong or non-forwarder legacy file at {path}")
    for old in COGNITIVE_LEGACY:
        module = old.removeprefix("fm/lean/Math/").removesuffix(".lean").replace("/", ".")
        require(not any(module in lib.get("roots", []) for lib in libs.values()),
                f"stale Lake root {module}")
    return COGNITIVE_HOMES


def blob_bytes(blob):
    return subprocess.check_output(["git", "cat-file", "blob", blob], cwd=ROOT)


def check_dispositions(owners):
    require(not (ALEPH / "Discovery").exists(), "Discovery directory still exists")
    rows = read_tsv(DISPOSITION, ["path"], 82)
    by_legacy = {f"fm/lean/Aleph/Discovery/{r['legacy'].replace(chr(92), '/')}": r for r in owners}
    for row in rows:
        path = ROOT / row["path"]
        kind = row["disposition"]
        if kind == "moved":
            successor = ROOT / row["successor"]
            require(successor.is_file(), f"missing moved file {row['successor']}")
            require(not path.exists(), f"source still present {row['path']}")
            require(successor.read_bytes() == blob_bytes(row["blob"]),
                    f"moved bytes changed {row['successor']}")
        elif kind == "pinned-blob":
            require(not path.exists(), f"pinned file still present {row['path']}")
            subprocess.check_output(["git", "cat-file", "-e", row["blob"]], cwd=ROOT)
        elif kind == "deleted-forwarder":
            require(not path.exists(), f"forwarder still present {row['path']}")
            owner = by_legacy[row["path"]]
            _blob, source = git_blob(row["blob"])
            node = dag.scan_file(ALEPH / owner["owner"], {})
            require(dag.blank_noncode(source).strip() == "import " + node["id"],
                    f"forwarder was not the owner import {row['path']}")
        elif kind == "replaced":
            require(not path.exists(), f"replaced file still present {row['path']}")
            require((ROOT / row["successor"]).is_file(), f"missing replacement {row['successor']}")
            subprocess.check_output(["git", "cat-file", "-e", row["blob"]], cwd=ROOT)
        else:
            raise ValueError(f"unknown disposition {kind}")
    return rows


def check(check_baseline=False):
    owners = read_tsv(CROSSWALK, ["legacy"], 29)
    require(not (ALEPH / "Discovery").exists(), "Discovery directory still exists")
    graph = json.loads(dag.OUT_PATH.read_text(encoding="utf-8"))
    nodes = {n["path"]: n for n in graph["file_nodes"]}
    aggregate = dag.scan_file(dag.AGGREGATE, {})["imports"]
    require(not any(m.startswith("Aleph.Discovery.") for m in aggregate), "aggregate uses redirect")
    occupied = [n.get("reading_address") for n in nodes.values()]
    theorem_names, by_owner, by_title = set(), {}, {}
    retained, added = 0, 0
    for row in owners:
        path = ALEPH / row["owner"]
        node = dag.scan_file(path, {})
        saved = nodes[node["path"]]
        address = node["reading_address"]
        require(re.fullmatch(r"[0-9]+(?:\.[0-9]+){4}", address) and
                occupied.count(address) == 1, f"bad or shared address {address}")
        require(node["rung"] == row["rung"] and saved["in_aggregate_closure"]
                and saved["section_id"] == f"aleph:sec_{address}"
                and saved["norm_sha16"] == node["norm_sha16"], f"stale DAG for {path}")
        require(aggregate.count(node["id"]) == 1, f"missing or repeated owner {path}")
        require(not any(m.startswith("Aleph.Discovery.") for m in node["imports"]),
                f"numbered owner imports redirect {path}")
        ns, decls = declarations(path)
        require(ns == row["namespace"], f"namespace changed in {path}")
        require(re.fullmatch(r"[0-9a-f]{40}", row["source_blob"]), f"invalid blob ID for {row['legacy']}")
        if check_baseline:
            old_count, new_count = check_history(row, ns, decls)
            retained += old_count
            added += new_count
        names = {k for k, kind in decls.items() if kind == "theorem"}
        require(len(names) == int(row["public_theorems"]), f"theorem count changed in {path}")
        require(not node["sorry_count"] and not node["custom_axiom_count"], f"proof hole in {path}")
        theorem_names.update(f"{ns}.{n}" for n in names)
        by_owner[node["path"]] = (ns, decls)
        by_title[Path(row["legacy"]).stem] = names
    require(len(theorem_names) == 1145, "public theorem census or namespace collision")
    tree_path = ALEPH / "_aleph_tree.json"
    require(tree_path.is_file(), "missing address tree")
    saved_tree = json.loads(tree_path.read_text(encoding="utf-8"))
    require(saved_tree == dag.address_tree_document(),
            "address tree does not match filenames")
    require("discovery_redirects" not in saved_tree, "address tree still lists Discovery redirects")
    require("discovery_redirects" not in saved_tree["counts"], "address tree still counts redirects")
    place_errors = dag.owner_import_place_errors(
        dag.AGGREGATE.read_text(encoding="utf-8"),
        [Path(row["owner"]).stem for row in owners],
    )
    require(not place_errors, place_errors[:3])
    if check_baseline:
        require((retained, added) == (1506, 3),
                f"historical declaration census differs: retained={retained}, added={added}")
        listed = subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", BASELINE, "fm/lean/Aleph/Discovery"],
            cwd=ROOT, text=True,
        ).splitlines()
        require(len(listed) == 78, f"baseline Discovery file count is {len(listed)}, not 78")
    read_tsv(COGOPS_LEDGER, ["id"], 152)
    claims = read_tsv(PO_LEDGER, ["id"], 117)
    ids = {c["id"] for c in claims}
    audit = read_tsv(PO_AUDIT, ["module", "theorem"], 352)
    for r in audit:
        require(r["theorem"] in by_title[r["module"]], f"wrong theorem owner {r}")
        require(not r["ledger_row"] or r["ledger_row"] in ids, f"unknown ledger reference {r}")
    require(sum(len(by_title[t]) for t in {r["module"] for r in audit}) == len(audit),
            "incomplete PO audit")
    errors = pfp.validate(PFP_LEDGER.read_text(encoding="utf-8"))
    require(not errors, errors[:3])
    for row in read_tsv(PFP_LEDGER, ["canonical_claim_id"], 708):
        if row["formalization_status"] == "none":
            continue
        modules = row["lean_module"].split("; ")
        for module in modules:
            if module not in by_owner:
                require(module in {
                    "fm/lean/Aleph/1.1.0.0.10.DetectorAdmissionLemmas.lean",
                    "fm/lean/Aleph/1.1.0.0.141.ProposalAdmissionBridge.lean"
                }, f"unknown module {module}")
                by_owner[module] = declarations(ROOT / module)
        used = set()
        for item in row["lean_declaration"].split("; "):
            name = re.sub(r" \(mp[r]?\)$", "", item)
            hits = [m for m in modules if name.removeprefix(by_owner[m][0] + ".") in by_owner[m][1]]
            require(len(hits) == 1, f"{row['canonical_claim_id']}: {item} matched {hits}")
            used.add(hits[0])
        require(used == set(modules), f"unused module for {row['canonical_claim_id']}")
    check_dispositions(owners)
    check_cognitive_homes()
    return sorted(theorem_names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", action="store_true")
    parser.add_argument("--check-history", action="store_true",
                        help="verify baseline blobs, the 78-file tree, and retained declaration names")
    args = parser.parse_args()
    names = check(check_baseline=args.check_history)
    if args.emit_lean:
        print("import Aleph")
        for name in names:
            print("#print axioms", name)
    else:
        print(f"Source check passed for 29 owners, {len(names)} theorem names, "
              "977 claim rows and 352 PO audit rows. Lean replay is separate.")
        print("CognitiveWarfare homes:")
        for home in COGNITIVE_HOMES:
            print(home)
        if args.check_history:
            print("Historical source check passed for 1,506 retained and 3 added declarations.")
            print("Baseline Discovery tree has 78 files.")
