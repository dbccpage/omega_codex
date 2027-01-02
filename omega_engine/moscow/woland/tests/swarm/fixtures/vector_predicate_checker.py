"""Independent subprocess fixture for the versioned sum-zero/zero-vector collision."""

import hashlib
import json
import sys
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def main(argv):
    if argv[0] == "prior":
        vector = json.loads(argv[1])
        print(json.dumps({"schema_version": "woland.test.sum-observation.v1", "predicate": "sum-zero",
                          "vector": vector, "sum": sum(vector), "accepted": sum(vector) == 0}))
        return 0
    path, seed, premises, contract = argv
    raw = Path(path).read_bytes()
    candidate = json.loads(raw)
    vector = candidate["vector"]
    if candidate["seed"] != seed or len(vector) != 2 or any(type(x) is not int for x in vector):
        return 2
    original = candidate["prior_receipt"]
    if (original["predicate"] != "sum-zero" or original["vector"] != vector
            or original["accepted"] is not True):
        return 2
    if seed == "sum-zero":
        holds = sum(vector) == 0
    elif seed == "zero-vector":
        holds = all(x == 0 for x in vector)
    else:
        return 2
    if not holds:
        print(json.dumps({"predicate": seed, "vector": vector, "accepted": False, "offered_receipt": original,
                          "nonzero_indices": [i for i, x in enumerate(vector) if x != 0]}))
        return 1
    check_file = Path(__file__).resolve()
    checker = {"checker_id": "finite-vector-predicate.v1",
               "sources": [{"path": str(check_file), "sha256": sha(check_file.read_bytes())}]}
    print(json.dumps({"checker_id": checker["checker_id"], "candidate_sha256": sha(raw),
                      "seed_sha256": sha(seed.encode()), "premises_sha256": sha(encoded(json.loads(premises))),
                      "contract_sha256": sha(Path(contract).read_bytes()),
                      "checker_source_sha256": sha(encoded(checker)), "accepted": True, "outcome": "ACCEPTED"}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
