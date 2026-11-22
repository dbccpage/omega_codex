"""PFP-F registration requires the public record and the four private trial arms."""

import json
from pathlib import Path

from .packet import encode


def verified_trial_receipt(db, artifact, raw_receipt):
    from .__main__ import DEFAULT_INDEX, index_entries

    root = Path(__file__).resolve().parents[1]
    directory = (root / DEFAULT_INDEX).parent / "pilot/registration"
    index = directory / "index.json"
    job = "PFP-F"
    entries = list(index_entries(index, root, job))
    if len(entries) != 1:
        raise ValueError("require the sole vetted PFP-F registration")
    _, expected_artifact, expected_receipt = entries[0]
    expected = json.loads(expected_receipt)
    submitted = json.loads(raw_receipt)
    # A standalone receipt may omit derived provenance. Verified provenance is
    # loaded from the canon and is always retained in the actual receipt.
    if "source_provenance" not in submitted:
        submitted["source_provenance"] = expected["source_provenance"]
    if artifact != expected_artifact or submitted != expected:
        raise ValueError(
            "PFP-F requires the exact vetted pilot artifact and scoped receipt"
        )
    manifest = json.loads(index.read_bytes())
    item = next(i for i in manifest if i["job"] == job)
    binding = db.execute(
        "SELECT leaf,value FROM inputs WHERE job=? AND slot=0", (job,)
    ).fetchone()
    if not binding or tuple(binding) != ("05-C", encode(item["input"])):
        raise ValueError("PFP-F requires its registered 05-C pilot input")
    check_private(db, artifact)
    return expected_receipt


def check_private(db, expected_artifact):
    from dag.derivations.integration.grade5_directed_search.campaign_evidence.pilot.registration import (
        audit,
    )

    actual = [
        audit.private_record(db, case, guarded) for case, guarded in audit.live.ARMS
    ]
    expected = json.loads(
        expected_artifact, object_pairs_hook=audit.pilot.object_without_duplicates
    )
    if len(actual) != 4 or any(
        r["provider_input_verified"] is not True or r["verdict"] != "FINITE_CHECKED"
        for r in actual
    ):
        raise ValueError(
            "PFP-F requires four independently checked loaded inputs and mathematical verdicts"
        )
    if audit.pilot.canonical(actual) != audit.pilot.canonical(expected):
        raise ValueError("PFP-F private replay differs from the vetted trial artifact")
