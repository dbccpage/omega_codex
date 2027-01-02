"""Synthetic rates for offline harness tests; these are not market-price observations."""

import hashlib
import json
from pathlib import Path

PRICING_EVIDENCE = b'{"kind":"offline-test-fixture","market_quote":false}\n'


def pricing_fixture():
    """Fresh mapping so mutation tests cannot alter another test's rates."""
    rows = {}
    for model, input_rate, output_rate in (
        ("claude-haiku-5-5", 100_000, 500_000),
        ("claude-sonnet-5-5", 2_000_000, 10_000_000),
    ):
        rows[model] = {
            "model_deployment_id": model,
            "input_microusd_per_mtok": input_rate,
            "output_microusd_per_mtok": output_rate,
            "effective_from_utc": "2026-10-23T14:50:07.000000Z",
            "observed_at_utc": "2026-10-23T14:50:07.000000Z",
            "stale_after_utc": "2026-10-24T14:50:07.000000Z",
            "evidence_digest": "sha256:" + hashlib.sha256(PRICING_EVIDENCE).hexdigest(),
        }
    return rows


def pricing_cli_args(directory):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=False)
    prices = directory / "synthetic-prices.json"
    evidence = directory / "synthetic-evidence.json"
    prices.write_text(json.dumps(pricing_fixture()), encoding="utf-8")
    evidence.write_bytes(PRICING_EVIDENCE)
    return ["--prices", str(prices), "--pricing-evidence", str(evidence)]
