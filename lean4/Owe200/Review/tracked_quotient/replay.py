"""Replay the tracked quotient review with the pinned OWE-200 verification driver."""
import hashlib
import importlib.util
import json
from pathlib import Path


def main():
    here = Path(__file__).resolve().parent
    driver = "../checked_environment/replay.py"
    expected = json.loads((here / "receipt.json").read_text())["review_file_sha256"][driver]
    if hashlib.sha256((here / driver).read_bytes()).hexdigest() != expected:
        raise SystemExit("Shared verification driver differs from its pinned source")
    spec = importlib.util.spec_from_file_location("owe200_verifier", here / driver)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    # Both reviews use the same repository root and receipt format.
    verifier.HERE = here
    verifier.main()


if __name__ == "__main__":
    main()
