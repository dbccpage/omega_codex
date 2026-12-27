"""Check the retired Discovery estate against numbered owners, ledgers, and blobs.

Run from any directory. --emit-lean writes a separate Lean audit to stdout.
This source check does not establish elaboration or axiom dependencies.
Baseline blobs, declaration kinds, and the 78-file baseline tree are checked
on every run. --self-test rejects the disposition and history mutations.
"""
import argparse
import copy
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
DISCOVERY_PARENT = "a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831"
# Declarations present in the numbered owner and absent from the baseline source.
ALLOWED_ADDED = {
    "0.4.1.13.1.HigherCellOnset.lean": {
        "epsilonOne": "def",
        "epsilonZero": "def",
        "splitDifferential": "def",
    },
    "0.2.3.1.1.TransformationDescent.lean": {
        "adequate_iff_fiberConstant": "theorem",
    },
}
_OWNER_IMPORT = re.compile(r"import Aleph\.«[^»]+»\Z")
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


def rev_parse(spec):
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--verify", spec], cwd=ROOT, text=True
        ).strip()
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"git rev-parse failed for {spec}") from exc


def object_type(spec):
    try:
        return subprocess.check_output(
            ["git", "cat-file", "-t", spec], cwd=ROOT, text=True
        ).strip()
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"git cat-file -t failed for {spec}") from exc


def discovery_paths(commit):
    try:
        output = subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", commit, "fm/lean/Aleph/Discovery"],
            cwd=ROOT, text=True,
        )
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"git ls-tree failed for {commit}") from exc
    return [line for line in output.splitlines() if line]


def git_blob(spec):
    try:
        blob = rev_parse(spec)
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
    extra = {name: decls[name] for name in set(decls) - set(old_decls)}
    allowed = ALLOWED_ADDED.get(row["owner"], {})
    require(extra == allowed,
            f"added declarations in {row['owner']} are {extra}, allowed {allowed}")
    return len(old_decls), len(extra)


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
    try:
        return subprocess.check_output(["git", "cat-file", "blob", blob], cwd=ROOT)
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"not a blob: {blob}") from exc


def is_one_line_owner_import(blob):
    text = blob_bytes(blob).decode("utf-8").strip()
    return _OWNER_IMPORT.fullmatch(text) is not None


def check_dispositions(owners, rows=None):
    require(not (ALEPH / "Discovery").exists(), "Discovery directory still exists")
    if rows is None:
        rows = read_tsv(DISPOSITION, ["path"], 82)
    else:
        require(len(rows) == 82, f"disposition fixture has {len(rows)} rows")
        require(len({r["path"] for r in rows}) == 82, "disposition fixture has duplicate paths")
    listed = discovery_paths(DISCOVERY_PARENT)
    require(sorted(r["path"] for r in rows) == sorted(listed),
            f"disposition paths are not the parent Discovery tree: {len(rows)} rows, {len(listed)} listed")
    by_legacy = {f"fm/lean/Aleph/Discovery/{r['legacy'].replace(chr(92), '/')}": r for r in owners}
    for row in rows:
        require(object_type(row["blob"]) == "blob",
                f"{row['path']} object {row['blob']} is not a blob")
        require(rev_parse(f"{DISCOVERY_PARENT}:{row['path']}") == row["blob"],
                f"parent blob mismatch for {row['path']}")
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
            require(row["path"] not in by_legacy,
                    f"pinned-blob names a forwarder {row['path']}")
            require(not is_one_line_owner_import(row["blob"]),
                    f"pinned-blob is a one-line owner import {row['path']}")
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
        else:
            raise ValueError(f"unknown disposition {kind}")
    return rows


def check():
    owners = read_tsv(CROSSWALK, ["legacy"], 29)
    require(not (ALEPH / "Discovery").exists(), "Discovery directory still exists")
    graph = json.loads(dag.OUT_PATH.read_text(encoding="utf-8"))
    nodes = {n["path"]: n for n in graph["file_nodes"]}
    aggregate = dag.scan_file(dag.AGGREGATE, {})["imports"]
    require(not any(m.startswith("Aleph.Discovery.") for m in aggregate), "aggregate uses redirect")
    occupied = [n.get("reading_address") for n in nodes.values()]
    theorem_names, by_owner, by_title = set(), {}, {}
    retained, added, column_sum = 0, 0, 0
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
        old_count, new_count = check_history(row, ns, decls)
        retained += old_count
        added += new_count
        names = {k for k, kind in decls.items() if kind == "theorem"}
        column = int(row["public_theorems"])
        column_sum += column
        allowed_theorems = sum(
            kind == "theorem" for kind in ALLOWED_ADDED.get(row["owner"], {}).values()
        )
        require(len(names) == column + allowed_theorems,
                f"theorem count changed in {path}: live={len(names)} column={column}")
        require(not node["sorry_count"] and not node["custom_axiom_count"], f"proof hole in {path}")
        theorem_names.update(f"{ns}.{n}" for n in names)
        by_owner[node["path"]] = (ns, decls)
        by_title[Path(row["legacy"]).stem] = names
    allowed_theorem_total = sum(
        kind == "theorem" for mapping in ALLOWED_ADDED.values() for kind in mapping.values()
    )
    require(column_sum == 1145, f"crosswalk theorem column sums to {column_sum}")
    require(len(theorem_names) == column_sum + allowed_theorem_total,
            f"public theorem census is {len(theorem_names)}")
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
    require(sum(len(mapping) for mapping in ALLOWED_ADDED.values()) == 4,
            "allowlist is not the four added declarations")
    require((retained, added) == (1506, 4),
            f"historical declaration census differs: retained={retained}, added={added}")
    baseline_files = discovery_paths(BASELINE)
    require(len(baseline_files) == 78,
            f"baseline Discovery file count is {len(baseline_files)}, not 78")
    cogops_rows = read_tsv(COGOPS_LEDGER, ["id"], 152)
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
    pfp_rows = read_tsv(PFP_LEDGER, ["canonical_claim_id"], 708)
    for row in pfp_rows:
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
    disposition_rows = check_dispositions(owners)
    check_cognitive_homes()
    return {
        "theorems": sorted(theorem_names),
        "owners": len(owners),
        "theorem_count": len(theorem_names),
        "claim_parts": (len(cogops_rows), len(claims), len(pfp_rows)),
        "audit": len(audit),
        "retained": retained,
        "added": added,
        "baseline_files": len(baseline_files),
        "disposition_rows": len(disposition_rows),
    }


def expect_fail(fn, label):
    try:
        fn()
    except ValueError:
        return
    raise SystemExit(f"mutation was accepted: {label}")


def self_test():
    owners = read_tsv(CROSSWALK, ["legacy"], 29)
    rows = read_tsv(DISPOSITION, ["path"], 82)
    pinned = [r for r in rows if r["disposition"] == "pinned-blob"]
    replaced = [r for r in rows if r["disposition"] == "replaced"]
    forwarders = [r for r in rows if r["disposition"] == "deleted-forwarder"]
    require(len(pinned) >= 2 and replaced and forwarders, "disposition kinds missing")

    bad = copy.deepcopy(rows)
    next(r for r in bad if r["path"] == pinned[0]["path"])["blob"] = DISCOVERY_PARENT
    expect_fail(lambda: check_dispositions(owners, bad), "pinned blob set to parent commit")

    bad = copy.deepcopy(rows)
    first = next(r for r in bad if r["path"] == pinned[0]["path"])
    second = next(r for r in bad if r["path"] == pinned[1]["path"])
    first["blob"], second["blob"] = second["blob"], first["blob"]
    expect_fail(lambda: check_dispositions(owners, bad), "pinned blobs swapped")

    bad = copy.deepcopy(rows)
    next(r for r in bad if r["path"] == replaced[0]["path"])["blob"] = DISCOVERY_PARENT
    expect_fail(lambda: check_dispositions(owners, bad), "replaced blob set to parent commit")

    bad = copy.deepcopy(rows)
    retagged = next(r for r in bad if r["path"] == forwarders[0]["path"])
    retagged["disposition"] = "pinned-blob"
    expect_fail(lambda: check_dispositions(owners, bad), "forwarder retagged pinned-blob")

    bad = copy.deepcopy(rows)
    next(r for r in bad if r["path"] == pinned[0]["path"])["path"] = (
        "fm/lean/Aleph/Discovery/not-a-real-file.lean"
    )
    expect_fail(lambda: check_dispositions(owners, bad), "pinned path replaced")

    row = next(r for r in owners if r["owner"] == "0.2.3.1.1.TransformationDescent.lean")
    ns, decls = declarations(ALEPH / row["owner"])
    corrupt = dict(row)
    corrupt["source_blob"] = "0" * 40
    expect_fail(lambda: check_history(corrupt, ns, decls), "corrupt source_blob")

    theorem = next(
        name for name, kind in decls.items()
        if kind == "theorem" and name != "adequate_iff_fiberConstant"
    )
    renamed = dict(decls)
    renamed["renamed_" + theorem] = renamed.pop(theorem)
    expect_fail(lambda: check_history(row, ns, renamed), "renamed public theorem")

    flipped = dict(decls)
    flipped[theorem] = "def"
    expect_fail(lambda: check_history(row, ns, flipped), "declaration kind changed")

    extra = dict(decls)
    extra["not_an_allowed_declaration"] = "theorem"
    expect_fail(lambda: check_history(row, ns, extra), "declaration past the allowlist")
    print("PRESERVATION_SELF_TEST_PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", action="store_true")
    parser.add_argument("--self-test", action="store_true",
                        help="reject disposition and history mutations")
    parser.add_argument("--check-history", action="store_true",
                        help="accepted for old callers; baseline comparison always runs")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        sys.exit(0)
    result = check()
    names = result["theorems"]
    if args.emit_lean:
        print("import Aleph")
        for name in names:
            print("#print axioms", name)
    else:
        cogops, po, pfp_n = result["claim_parts"]
        claim_rows = cogops + po + pfp_n
        print(
            f"Source check passed for {result['owners']} owners, {result['theorem_count']} theorem names, "
            f"{claim_rows} claim rows ({cogops}+{po}+{pfp_n}) and {result['audit']} PO audit rows. "
            "Lean replay is separate."
        )
        print("CognitiveWarfare homes:")
        for home in COGNITIVE_HOMES:
            print(home)
        print(f"Historical source check: retained={result['retained']} added={result['added']}.")
        print(f"Baseline Discovery tree has {result['baseline_files']} files.")
        print(f"Parent Discovery disposition paths: {result['disposition_rows']}.")
