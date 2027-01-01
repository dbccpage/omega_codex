"""Validate one batch review form and its reviewed case records."""
import argparse
import hashlib
from collections import Counter
import json
from pathlib import Path

from jsonschema import Draft202012Validator

HERE = Path(__file__).resolve().parent
SCHEMA = json.loads((HERE / "training-batch.schema.json").read_text())
VALIDATOR = Draft202012Validator(SCHEMA)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def decision_prompt(record):
    """Project only inputs and contemporaneous observations for evidence review."""
    return {"input": record["input"], "observations": [
        {"name": check["name"], "outcome": check["outcome"], "observed": check["observed"]}
        for check in record["observations"] if check["visibility"] == "available_at_decision"
    ]}


def validate_batch(result, cases):
    VALIDATOR.validate(result)
    require(result["record_type"] == "results", "expected a results record")
    ids, families = set(), {}
    decisions = Counter()
    controls = Counter()
    control_kinds = set()
    dispositions = Counter()
    splits = Counter()
    for record in cases:
        VALIDATOR.validate(record)
        require(record["record_type"] == "case", "expected a case record")
        key = record["case_id"]
        require(record["batch_id"] == result["batch_id"], f"{key}: wrong batch")
        require(key not in ids, f"{key}: duplicate case ID")
        ids.add(key)
        split = record["split"]
        if split != "unassigned":
            previous = families.setdefault(record["family_key"], split)
            require(split == previous, f"{key}: family spans multiple splits")
        if record["cohort"] == "production":
            decisions[record["target"]["action"]] += 1
            dispositions[record["dataset"]["disposition"]] += 1
            if split != "unassigned":
                splits[split] += 1
        else:
            controls[record["control_outcome"]] += 1
            control_kinds.add(record["control_kind"])
        comparison = record["target"]["axiom_comparison"]
        if comparison and all(comparison[k] is not None for k in ("existing", "proposed_owner")):
            added = set(comparison["proposed_owner"]) - set(comparison["existing"])
            require(added == set(comparison["replacement_increase"]), f"{key}: inconsistent axiom sets")

    if result["status"] == "not_run":
        require(not ids, "unrun batch contains cases")
    paths = [artifact["path"] for artifact in result["artifacts"]]
    require(len(paths) == len(set(paths)), "duplicate artifact path")
    metrics = result["measurements"]
    if metrics is None:
        return
    count = metrics["discovery"]["production_requests_selected"]
    require(sum(metrics["production_replay"].values()) == count, "production replay total differs")
    require(sum(metrics["build"].values()) == result["selection"]["closure_modules"], "build total differs")
    totals = metrics["decisions"]
    for action in ("reuse_owner", "preserve_existing", "defer"):
        require(decisions[action] == totals[action], f"{action}: decision total differs")
    if result["stages"]["review"] == "complete":
        require(sum(decisions.values()) == count, "missing reviewed production cases")
    require(totals["edits_applied"] <= totals["edits_proposed"], "applied edits exceed proposals")
    require(totals["passing_compatibility_checks"] >= totals["edits_applied"], "missing compatibility checks")
    if result["publication"]["state"] == "approved":
        required_controls = SCHEMA["$defs"]["case"]["properties"]["control_kind"]["enum"]
        require(control_kinds == set(required_controls), "missing required control kind")
        for key, value in metrics["controls"].items():
            require(controls[key] == value, f"{key}: control total differs")
        for key in ("eligible", "quarantined", "evaluation_only"):
            require(dispositions[key] == metrics["dataset"][key], f"{key}: disposition total differs")
        for key in ("train", "validation", "test"):
            require(splits[key] == metrics["dataset"][key], f"{key}: split total differs")
        required = json.loads((HERE / "results.template.json").read_text())["artifacts"]
        present = {a["path"] for a in result["artifacts"] if a["status"] == "present"}
        require(all(a["path"] in present for a in required), "missing publication artifact")
        discovery = metrics["discovery"]
        require(discovery["clusters_found"] == discovery["clusters_saved"], "partial cluster list")


def verify_artifacts(result, root, cases_path):
    root = root.resolve()
    for entry in result["artifacts"]:
        if entry["status"] != "present":
            continue
        path = (root / entry["path"]).resolve()
        require(not Path(entry["path"]).is_absolute() and path.is_relative_to(root),
                f"{path}: artifact is outside the run directory")
        if entry["path"] == "cases.jsonl":
            require(path == cases_path.resolve(), "supplied cases differ from manifest path")
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        require(digest.hexdigest() == entry["sha256"], f"{path}: artifact digest differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("cases", type=Path)
    args = parser.parse_args()
    result = json.loads(args.results.read_text())
    with args.cases.open(encoding="utf-8") as stream:
        validate_batch(result, (json.loads(line) for line in stream))
    verify_artifacts(result, args.results.parent, args.cases)
