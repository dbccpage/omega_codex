"""Replay the list recursor, compatible environments and internal selection results."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys


def main():
    here = Path(__file__).resolve().parent
    driver = "../core_soundness/replay.py"
    path = here / driver
    receipt = json.loads((here / "receipt.json").read_bytes())
    if hashlib.sha256(path.read_bytes()).hexdigest() != receipt["review_file_sha256"][driver]:
        raise SystemExit("The shared replay driver differs from its pinned source")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("owe200_verifier", path)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    verifier.HERE = here
    verifier.ROOT = here.parents[4]
    verifier.main()


if __name__ == "__main__":
    main()
