"""Source-bound decisions for the historical open findings."""
from collections import defaultdict
import json
from pathlib import Path
from subprocess import CalledProcessError

from governance.rust.math_ownership import census, inspection
from .git_sources import EDITION, LEDGER, document, git, tree

HERE = Path(__file__).resolve().parent


def successor_paths(rev):
    paths = git("ls-tree", "-rz", "--name-only", rev, "--", LEDGER).split(b"\0")
    return {p.decode() for p in paths if p.endswith(b"_successor.json")}


def load_decisions(target, cohort):
    reviews = {}
    for line in (HERE / "reviews.jsonl").read_bytes().splitlines():
        review = json.loads(line)
        key = (review["finding_id"], review["sha256"])
        if key in reviews:
            raise ValueError(f"Duplicate source review {key}")
        reviews[key] = review

    successors = json.loads((HERE / "successors.json").read_text())
    current = successor_paths(target)
    for path in sorted(current | successor_paths(EDITION)):
        stored = json.loads(document(target if path in current else EDITION, path))
        fid = stored["finding"]["finding_id"]
        if fid not in cohort:
            continue
        if path in current:
            try:
                successors.append(published_successor(path, stored))
            except (KeyError, TypeError) as error:
                successors.append({"finding_id": fid,
                                   "missing": f"Incomplete successor receipt {path}: {error}"})
        else:
            successors.append({"finding_id": fid,
                               "missing": f"Published successor receipt is absent at {path}."})
    by_id = defaultdict(list)
    for successor in successors:
        by_id[successor["finding_id"]].append(successor)
    return reviews, by_id


def published_successor(path, stored):
    finding = stored["finding"]
    result = {"finding_id": finding["finding_id"], "predecessor": stored["predecessor"],
              "tested_revision": stored["tested_revision"], "caller": stored["caller"],
              "providers": [stored["provider"]], "evidence": finding["evidence"],
              "reason": finding["reason"], "runs": stored["verification"]["runs"],
              "receipt": path}
    if (finding["status"] != "resolved" or finding["remediation"]["status"] != "verified"
            or finding["canonical_provider"]["status"] != "existing_verified"
            or finding["canonical_provider"]["path"] != stored["provider"]["path"]
            or {run["command"] for run in result["runs"]} != set(finding["remediation"]["tests"])):
        result["missing"] = f"Inconsistent remediation, provider or test binding in {path}."
    return result


def validate_receipt(receipt, row, finding, path, inputs):
    """Return the first missing binding. A changed provider invalidates closure."""
    if "missing" in receipt:
        return receipt["missing"]
    prior = receipt["predecessor"]
    if any(prior.get(k) != row[k] for k in ("file_id", "path", "sha256")):
        return "The receipt does not bind this historical file."
    if (receipt["finding_id"] != finding["finding_id"] or prior["status"] != "open"
            or prior["evidence"] != finding["evidence"]):
        return "The receipt does not bind the historical open finding and span."
    caller = receipt["caller"]
    if caller["path"] != path or not receipt["providers"]:
        return "The successor is missing the mapped caller or its provider."
    bound = [caller, *receipt["providers"]]
    if len({b["path"] for b in bound}) != len(bound):
        return "The caller and provider bindings must name distinct sources."
    if not receipt["runs"] or any(not run["command"] or not run["passed_tests"]
                                  for run in receipt["runs"]):
        return "The successor lacks named passing tests and their commands."
    for source in bound:
        p = source["path"]
        if p not in inputs or census.digest(inputs[p]) != source["sha256"]:
            return f"Current source differs from the tested binding for {p}."
        rev = receipt["tested_revision"]
        if p not in tree(rev) or census.digest(document(rev, p)) != source["sha256"]:
            return f"The tested revision does not match the source binding for {p}."
    try:
        inspection.check_span(receipt["evidence"], inputs[path])
    except census.CensusError as error:
        return f"The successor caller span failed verification: {error}"
    return None


def disposition(row, finding, path, inputs, sha, reviews, successors):
    fid = finding["finding_id"]
    if path is None:
        return {"status": "pending_evidence", "reason": "Missing confirmed current file identity."}
    receipts = successors.get(fid, [])
    if len(receipts) > 1:
        return {"status": "pending_evidence", "reason": "Multiple successor receipts claim this ID."}
    if receipts:
        receipt = receipts[0]
        try:
            reason = validate_receipt(receipt, row, finding, path, inputs)
        except (KeyError, TypeError) as error:
            reason = f"Incomplete successor binding: {error}"
        except CalledProcessError:
            reason = f"Cannot read the receipt's tested revision {receipt.get('tested_revision')}."
        if reason:
            return {"status": "pending_evidence", "reason": reason}
        return {"status": "resolved_by_receipt", "reason": receipt["reason"],
                "evidence": receipt["evidence"], "receipt": receipt["receipt"],
                "tested_revision": receipt["tested_revision"], "caller": receipt["caller"],
                "providers": receipt["providers"], "runs": receipt["runs"]}
    if sha == row["sha256"]:
        return {"status": "carried_open", "reason": finding["reason"],
                "evidence": finding["evidence"]}
    reviewed = reviews.get((fid, sha))
    if reviewed is None or reviewed["path"] != path:
        return {"status": "pending_evidence",
                "reason": "Edited source has no review for this finding, path and digest."}
    try:
        inspection.check_span(reviewed["evidence"], inputs[path])
    except (census.CensusError, KeyError, TypeError) as error:
        return {"status": "pending_evidence", "reason": f"Invalid current review span: {error}"}
    return {"status": "revalidated_open", "evidence": reviewed["evidence"],
            "reason": reviewed["reason"]}
