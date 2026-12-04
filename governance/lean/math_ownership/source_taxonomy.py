"""Join the Slice 2 Lean source review to the native DAG and the imported TFQM Atlas."""

import argparse
import csv
import hashlib
import io
import json
import sys
from collections import defaultdict
from pathlib import Path, PurePosixPath

from audit import REPO, git, math_review_destinations, pinned, pinned_blobs, tree
from compare_moves import MAP, read_checkpoint
from mixed_declarations import declaration_report, load_decisions
from tfqm_contracts import GRAPH, ROOT as CONTRACT_PATH, fixture_roles


COHORT = "2262b47cea76e6ff04e581de621ebd308d0a301a"
GLEASON_AUDIT = "dag/derivations/tfqm/derivations/evidence/lean_receipts/gleason_lean_audit.json"
CATALOG_SHA256 = "96e32e9ed6eda1218945729c2d35fce904b03bc8e00f354ed44514df54da27fd"
REGISTER = REPO / "fm/lean/SourceTaxonomy.tsv"
COLUMNS = (
    "source", "source_blob", "source_sha256", "source_collection", "role", "disposition",
    "purpose", "review_evidence", "slice2_parse_status", "slice2_named_declarations",
    "mixed_declarations_reviewed", "contract_node", "paired_source", "source_lake_targets", "native_artifact_roles", "native_dag_ids",
    "reviewed_subjects", "atlas_file_topic", "atlas_primary_claims", "atlas_claim_specific",
    "atlas_context_claims", "tfqm_source_ids", "tfqm_stages", "tfqm_stage_topics", "current_home",
    "current_blob", "reviewed_math_destination", "proposed_home", "proposed_existing_blob", "home_basis", "other_exact_sources", "placement",
)
ROLES = {
    "relocate_math": "mathematical implementation",
    "reuse_existing_math_source": "shared mathematical implementation",
    "retain_verification_fixture": "verification fixture",
    "retain_with_application": "application or study",
    "extract_math": "mixed application and mathematics",
    "retain_shared_implementation": "shared implementation",
    "preserve_historical": "historical source edition",
}


def table(revision, path):
    return csv.DictReader(io.StringIO(pinned(revision, path)), delimiter="\t")


def lean_tree(revision, *paths):
    return {path: oid for path, mode, _, oid in tree(revision, *paths)
            if path.endswith(".lean") and mode in ("100644", "100755")}


def atlas_links():
    import yaml

    edition = yaml.load(pinned(COHORT, "atlas/atlas_claim_map.yaml"),
                        Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
    return edition["dag_to_ledger"]


def tfqm_references(cohort=None):
    """Index imported ledger IDs and stages. Native DAG IDs come from its artifact index."""
    if cohort is None:
        cohort = lean_tree(COHORT, "lean4")
    audit = json.loads(pinned(COHORT, GLEASON_AUDIT))
    # The upstream audit pins its build inputs as well as its module and dependency sources.
    declared = {f"lean4/{name.replace('.', '/')}.lean" for name in audit["modules"] + audit["dependencies"]}
    candidates = {p for p in audit["pins"] if p in declared and p in cohort}
    originals = {p for p, data in pinned_blobs(COHORT, candidates)
                 if hashlib.sha256(data).hexdigest() == audit["pins"][p]}
    refs = defaultdict(set)
    stages = defaultdict(set)
    for row in table(COHORT, "atlas/reconstruction_tfqm.tsv"):
        stages[row["id"]].add(row["stage"])
        record = json.loads(row["full_source_record"])
        for item in record.get("lean4", []) + record.get("lean", []):
            if isinstance(item, str):
                path = item.split("#", 1)[0].split(":", 1)[0]
                if path.startswith("lean4/") and path.endswith(".lean"):
                    membership = (row["id"], row["stage"])
                    refs["lean4/Tfqm/" + path.removeprefix("lean4/")].add(membership)
                    if path in originals:
                        refs[path].add(membership)
    return refs, stages


def source_role(path, decision):
    if path.name == "lakefile.lean":
        return "Lake package configuration"
    if path.parts[1:4] == ("Tfqm", "Contract", "Challenge"):
        return "challenge statement"
    if path.parts[1:4] == ("Tfqm", "Contract", "Solution"):
        return "submitted solution"
    return ROLES[decision]


def joined(values):
    return ",".join(sorted(set(filter(None, values))))


def current_owner(source, original, current, moves):
    home = moves.get(source, source)
    if home != source and (not home.startswith("fm/lean/") or source in current):
        raise ValueError(f"Ambiguous source ownership: {source} -> {home}")
    if home not in current or (home != source and current[home] != original):
        raise ValueError(f"Lost or changed source during transfer: {source} -> {home}")
    return home


def proposed_home(source, home, current_blob, copies, review):
    """Record the reason for a proposed owner without treating a plan as a transfer."""
    if home.startswith("fm/lean/"):
        return home, "verified transfer"
    candidates = [p for p in copies[current_blob] if p.startswith("fm/lean/")]
    reviewed = review["canonical_path"]
    if reviewed in candidates:
        return reviewed, "reviewed exact FM source"
    if len(candidates) == 1:
        return candidates[0], "existing exact FM source; verify public imports"
    decision = review["disposition"]
    if decision in ("relocate_math", "reuse_existing_math_source"):
        return reviewed, "Slice 2 mathematical destination; verify subject and imports"
    relative = PurePosixPath(source).relative_to("lean4")
    if decision == "retain_verification_fixture":
        return str(PurePosixPath("fm/lean/ProofChecks") / relative), "verification in its source programme"
    if relative.parts[0] == "DerivationSources":
        relative = PurePosixPath("Studies", *relative.parts[1:])
    elif len(relative.parts) == 1:
        relative = PurePosixPath("Studies", relative)
    basis = ("application owner; review named declarations for extraction" if decision == "extract_math"
             else "source programme; verify its Lake package")
    return str(PurePosixPath("fm/lean") / relative), basis


def rows(checkpoint, target):
    summary, catalog = read_checkpoint(checkpoint)
    if summary["catalog_sha256"] != CATALOG_SHA256:
        raise ValueError("The checkpoint differs from the reviewed Slice 2 catalog")
    initial = lean_tree(COHORT, "lean4")
    current = lean_tree(target, "lean4", "fm/lean")
    moves = json.loads(pinned(target, MAP))
    extra = {p for p in current if p.startswith("lean4/")} - initial.keys()
    if extra:
        raise ValueError(f"New sources need an ownership review: {sorted(extra)}")
    copies = defaultdict(list)
    for path, blob in current.items():
        copies[blob].append(path)
    subjects = {r["path"]: r for r in table(COHORT, "dag/taxonomy/file_estate.tsv")}
    artifacts = defaultdict(set)
    for row in table(COHORT, "dag/taxonomy/artifact_references.tsv"):
        artifacts[row["path"]].add(row["artifact_role"])
    indexed = {r["path"]: r for r in table(COHORT, "atlas/derivation_files.tsv")}
    atlas = atlas_links()
    tfqm, source_stages = tfqm_references(initial)
    stages = json.loads(pinned(COHORT, "dag/taxonomy/source_stage_topics.json"))["tfqm"]
    topics = {s["stage"]: s["topics"] for s in stages}
    decisions = math_review_destinations(target, {p: catalog[p]["review"] for p in initial})
    mixed = {p: catalog[p] for p in initial if decisions[p]["disposition"] == "extract_math"}
    ledger = pinned(target, "governance/lean/math_ownership/mixed_declarations.tsv").encode()
    declarations = declaration_report(mixed, load_decisions(ledger), current, moves)
    reviewed_counts = {entry["source"]: sum(d["action"] in ("propose_extraction", "retain_with_caller")
                                           for d in entry["declarations"]) for entry in declarations}
    contract_paths = {p for p in initial if p.startswith(CONTRACT_PATH)}
    fixture_sources = {p: b.decode() for p, b in pinned_blobs(COHORT, contract_paths)}
    source_graph = json.loads(pinned(COHORT, GRAPH))
    fixtures, _ = fixture_roles(fixture_sources, {n["id"] for n in source_graph["nodes"]})
    if fixtures.keys() != contract_paths:
        raise ValueError("Unrecognized TFQM contract source or missing counterpart")
    changed = {p for p, blob in initial.items() if catalog[p]["git_blob"] != blob}
    digests = {p: hashlib.sha256(data).hexdigest() for p, data in pinned_blobs(COHORT, changed)}
    for source, blob in sorted(initial.items()):
        review = decisions[source]
        disposition = review["disposition"]
        path = PurePosixPath(source)
        collection = path.parent.as_posix()
        home = current_owner(source, blob, current, moves)
        native = subjects.get(source, {})
        ids = native.get("referencing_dag_ids", "").split(",")
        claims = [atlas.get(i, {}) for i in ids if i]
        entry = indexed.get(source, {})
        fixture = fixtures.get(source, {})
        node = fixture.get("dag_node", "")
        refs = tfqm.get(source, set()) | {(node, stage) for stage in source_stages.get(node, ())}
        state = "placed" if home.startswith("fm/lean/") else "at_original"
        if source in changed:
            state += "_edited_since_slice2"
        if current[home] != blob:
            state += "_current_edition_changed"
        plan, basis = proposed_home(source, home, current[home], copies, review)
        existing = current.get(plan, "")
        if existing and existing != current[home]:
            basis = "different edition at proposed home; reconcile declarations and imports"
        yield (source, blob, digests.get(source, catalog[source]["sha256"]), collection,
               fixture.get("role") or source_role(path, disposition), disposition, review["reason"], review["evidence"],
               catalog[source]["syntax_status"], len(catalog[source]["declarations"]), reviewed_counts.get(source, ""),
               fixture.get("dag_node", ""), fixture.get("paired_path", ""),
               joined(catalog[source]["lake_targets"]), joined(artifacts[source]), joined(ids),
               native.get("linked_reviewed_subjects", ""),
               entry.get("topic", "") if entry.get("git_blob") == blob else "",
               *(joined(c for claim in claims for c in claim.get(role, []))
                 for role in ("primary", "claim_specific", "context")),
               joined(i for i, _ in refs), joined(s for _, s in refs),
               joined(t for _, s in refs for t in topics.get(s, [])), home, current[home],
               review.get("canonical_path", "") if disposition in ("relocate_math", "reuse_existing_math_source") else "",
               plan, existing, basis,
               "|".join(sorted(p for p in copies[current[home]] if p != home)), state)


def render(records):
    buffer = io.StringIO(newline="")
    writer = csv.writer(buffer, delimiter="\t", lineterminator="\n")
    writer.writerow(COLUMNS)
    writer.writerows(records)
    return buffer.getvalue().encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", required=True, type=Path)
    parser.add_argument("--target", default="HEAD")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    target = git("rev-parse", "--verify", "--end-of-options", args.target + "^{commit}").decode().strip()
    result = render(rows(args.checkpoint, target))
    if args.check:
        if REGISTER.read_bytes() != result:
            parser.exit(1, "The source taxonomy differs from the Git evidence\n")
        print(f"Verified {len(result.splitlines()) - 1} source rows at {target}")
    else:
        sys.stdout.buffer.write(result)


if __name__ == "__main__":
    main()
