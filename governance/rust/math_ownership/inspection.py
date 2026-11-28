"""Join source-bound ownership decisions to the complete Rust byte census."""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import json
from pathlib import Path
import sys
import tempfile

from jsonschema import Draft202012Validator
from jsonschema.exceptions import ValidationError
from governance.rust.math_ownership import census as c

HERE = Path(__file__).resolve().parent
REVIEW_FIELDS = ("classification", "dirty", "review", "findings")
REVIEW_KEYS = {"path", "file_id", "sha256", *REVIEW_FIELDS}


def rows(path):
    return [json.loads(line) for line in path.read_bytes().splitlines()]


def source_lines(data):
    """Use the LF rows reported by the Rust parser, including inside literals.

    str.splitlines also treats control characters and Unicode separators as
    new rows. Those characters can occur within one Rust source row.
    """
    text = data.decode("utf-8")
    if not text:
        return []
    lines = text.split("\n")
    return lines[:-1] if text.endswith("\n") else lines


def check_span(span, data):
    """Check LF coordinates, or the explicit file-level empty-source marker.

    A zero-byte source has no rows. Its sole evidence marker is a null symbol
    at 1..1; it records inspection of the empty file, not an existing row.
    """
    if not data:
        if span != {"symbol": None, "start_line": 1, "end_line": 1}:
            raise c.CensusError("Empty source requires null-symbol file evidence at 1..1")
        return
    lines = source_lines(data)
    start, end = span["start_line"], span["end_line"]
    if not (1 <= start <= end <= len(lines)):
        raise c.CensusError("Evidence span is outside the current source")
    symbol = span["symbol"]
    if symbol is not None and symbol not in "\n".join(lines[start - 1:end]):
        raise c.CensusError(f"Evidence symbol absent from its span: {symbol}")


def provider_index(providers, inputs):
    result = {}
    for provider in providers:
        key = (provider["package"], provider["path"], provider["symbol"])
        if key in result:
            raise c.CensusError("Duplicate provider catalog entry")
        data = inputs.get(provider["path"])
        if data is None or c.digest(data) != provider["sha256"]:
            raise c.CensusError("Stale provider source")
        for span in provider["evidence"]:
            check_span(span, data)
        if not provider["evidence"] or not provider["contract"] or not provider["limits"]:
            raise c.CensusError("Provider catalog needs evidence, contract and limits")
        result[key] = provider
    return result


def check_remediation(finding):
    """Keep proposed work open; require a complete routine for a resolution.

    These are publication integrity checks, not proof that recorded test
    commands ran or that a provider's mathematical contract is correct.
    """
    routine = finding["remediation"]
    provider = finding["canonical_provider"]
    resolved = finding["status"] == "resolved"
    verified = routine is not None and routine["status"] == "verified"
    if resolved != verified:
        raise c.CensusError("Resolved findings require verified remediation, and conversely")
    if routine is not None:
        for field in ("callers", "preserved_contracts", "tests"):
            if not routine[field] or any(not value.strip() for value in routine[field]):
                raise c.CensusError(f"Remediation needs nonempty {field}")
        if routine["action"] in ("reuse_provider", "extract_to_provider", "extend_provider"):
            if provider is None or routine["destination"] != provider["path"]:
                raise c.CensusError("Provider remediation needs a matching destination")
            if verified and provider["status"] != "existing_verified":
                raise c.CensusError("Verified provider remediation needs a verified provider")
    if provider is not None:
        if provider["status"] not in ("candidate", "existing_verified"):
            raise c.CensusError("Provider status is not supported by completed inspection")
        if provider["status"] == "existing_verified" and not verified:
            raise c.CensusError("Verified provider requires verified remediation")


def build_view(base, reviews, inputs, providers, schema):
    """Only explicit source-bound decisions can set classification or dirty."""
    c.validate_records(base, schema)  # The census remains unreviewed discovery data.
    source_paths = {p for p in inputs if p.endswith(".rs")}
    if {r["path"] for r in base} != source_paths:
        raise c.CensusError("Census rows do not cover the Rust source set")
    for row in base:
        data = inputs[row["path"]]
        if row["sha256"] != c.digest(data) or row["bytes"] != len(data):
            raise c.CensusError("Stale census source row")
    catalog = provider_index(providers, inputs)
    records = {row["path"]: copy.deepcopy(row) for row in base}
    seen = set()
    validator = Draft202012Validator(schema)
    finding_ids = set()
    for decision in reviews:
        if set(decision) != REVIEW_KEYS:
            raise c.CensusError("Unexpected or missing review fields")
        path = decision["path"]
        if path in seen or path not in records:
            raise c.CensusError("Duplicate or orphan review")
        seen.add(path)
        row = records[path]
        if decision["file_id"] != row["file_id"] or decision["sha256"] != row["sha256"]:
            raise c.CensusError("Review identity or hash differs from current census")
        if path not in inputs or c.digest(inputs[path]) != row["sha256"]:
            raise c.CensusError("Stale review source")
        row.update({key: copy.deepcopy(decision[key]) for key in REVIEW_FIELDS})
        validator.validate(row)
        review = row["review"]
        if review["status"] != "complete" or review["reviewed_sha256"] != row["sha256"]:
            raise c.CensusError("A decision must be a completed current-hash review")
        for span in review["evidence"]:
            check_span(span, inputs[path])
        open_findings = 0
        for finding in row["findings"]:
            if finding["finding_id"] in finding_ids:
                raise c.CensusError("Duplicate finding ID")
            finding_ids.add(finding["finding_id"])
            check_span(finding["evidence"], inputs[path])
            if finding["status"] == "open":
                open_findings += 1
            provider = finding["canonical_provider"]
            if provider is not None:
                key = (provider["package"], provider["path"], provider["symbol"])
                if key not in catalog or not provider["contract_comparison"]:
                    raise c.CensusError("Provider candidate needs catalog evidence and contract comparison")
            check_remediation(finding)
        if row["dirty"] != bool(open_findings):
            raise c.CensusError("Dirty must agree with open ownership findings")
    return [records[path] for path in sorted(records)]


def collect(root):
    out = root / "governance/rust/math_ownership"
    bound_paths = [out / name for name in (
        "census_manifest.json", "files.jsonl", "reviews.jsonl", "providers.jsonl",
        "file_record.schema.json", "inspection.py", "inspection_tests/test_inspection.py")]
    bound_inputs = {path: path.read_bytes() for path in bound_paths}
    manifest = json.loads(bound_inputs[out / "census_manifest.json"])
    for name, info in manifest["artifacts"].items():
        data = (out / name).read_bytes()
        if c.digest(data) != info["sha256"] or len(data) != info["bytes"]:
            raise c.CensusError(f"Altered census artifact: {name}")
    for info in manifest["tool_inputs"]:
        if c.digest((root / info["path"]).read_bytes()) != info["sha256"]:
            raise c.CensusError("Census tooling differs from its manifest")
    policy = json.loads((out / "exclusions.json").read_bytes())
    paths, excluded, links = c.discover(root, policy)
    inputs = c.snapshot(root, paths)
    c.reconcile(root, paths, policy)
    expected = {r["path"]: (r["sha256"], r["bytes"]) for r in manifest["inputs"]}
    actual = {p: (c.digest(data), len(data)) for p, data in inputs.items()}
    if actual != expected:
        raise c.CensusError("Sources differ from the census; refresh discovery before inspection")
    decision_bytes = (out / "reviews.jsonl").read_bytes()
    provider_bytes = (out / "providers.jsonl").read_bytes()
    base = rows(out / "files.jsonl")
    reviews = [json.loads(line) for line in decision_bytes.splitlines()]
    providers = [json.loads(line) for line in provider_bytes.splitlines()]
    schema = json.loads((out / "file_record.schema.json").read_bytes())
    view = build_view(base, reviews, inputs, providers, schema)
    progress = {
        "schema": "omega.rust-math-ownership.inspection/v1",
        "status": "complete" if len(reviews) == len(base) else "in_progress",
        "source_revision": manifest["source_revision"],
        "layout_prerequisite_merge": manifest["layout_prerequisite_merge"],
        "census_pr_merge": "d158bc5b1b43e1e82a5d959fa6387a44b9440a84",
        "total_files": len(base), "reviewed": len(reviews), "pending": len(base) - len(reviews),
        "pure_math": sum(r["classification"] == "pure_math" for r in view),
        "non_math": sum(r["classification"] == "non_math" for r in view),
        "dirty": sum(r["dirty"] is True for r in view),
        "open_findings": sum(f["status"] == "open" for r in view for f in r["findings"]),
        "provider_catalog": "partial_capability_inspection",
        "catalog_entries": len(providers),
        "pending_by_directory": dict(sorted(Counter(
            str(Path(r["path"]).parent).replace("\\", "/") for r in view
            if r["review"]["status"] != "complete").items())),
        "bindings": {
            "census_manifest": c.digest((out / "census_manifest.json").read_bytes()),
            "reviews": c.digest(decision_bytes), "providers": c.digest(provider_bytes),
            "tool": c.digest((out / "inspection.py").read_bytes()),
            "tests": c.digest((out / "inspection_tests/test_inspection.py").read_bytes()),
        },
    }
    if (paths, excluded, links) != c.discover(root, policy) or inputs != c.snapshot(root, paths):
        raise c.CensusError("Sources changed during inspection publication")
    if decision_bytes != (out / "reviews.jsonl").read_bytes() or provider_bytes != (out / "providers.jsonl").read_bytes():
        raise c.CensusError("Decisions or provider catalog changed during publication")
    if any(path.read_bytes() != data for path, data in bound_inputs.items()):
        raise c.CensusError("Inspection inputs changed during publication")
    output = b"".join(c.encode(row) for row in view)
    progress["ownership_sha256"] = c.digest(output)
    return {"ownership.jsonl": output,
            "review_progress.json": (json.dumps(progress, sort_keys=True, indent=2) + "\n").encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    root = HERE.parents[2]
    artifacts = collect(root)
    for name, data in artifacts.items():
        path = HERE / name
        if args.check:
            if path.read_bytes() != data:
                raise c.CensusError(f"Stale ownership artifact: {name}")
        else:
            with tempfile.NamedTemporaryFile(dir=HERE, delete=False) as handle:
                temp = Path(handle.name)
                handle.write(data)
            try:
                temp.replace(path)
            finally:
                temp.unlink(missing_ok=True)
    progress = json.loads(artifacts["review_progress.json"])
    print(json.dumps({k: progress[k] for k in (
        "status", "total_files", "reviewed", "pending", "pure_math", "non_math", "dirty", "open_findings")}))
    if args.require_complete and progress["status"] != "complete":
        raise c.CensusError("Slice 2 is incomplete; unreviewed files remain")


if __name__ == "__main__":
    try:
        main()
    except (c.CensusError, OSError, ValueError, ValidationError) as error:
        print(f"Inspection refused: {error}", file=sys.stderr)
        sys.exit(1)
