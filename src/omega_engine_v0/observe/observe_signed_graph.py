"""Independent observation of one signed triangle.

The obstruction bit is the XOR of the three edge signs. The protected
distinction is the XOR of the other three signs printed by the Rust entry.
This file does not build a spanning tree and does not import the Rust crate.
"""

import json
import subprocess
import sys
from pathlib import Path


# Bowtie edge list owned by this file. Parity is the XOR along the vertex cycle.
EDGES = (
    (0, 1, 1),
    (1, 2, 1),
    (2, 0, 1),
    (0, 3, 0),
    (3, 4, 0),
    (4, 0, 0),
)


def syndrome_class(obstruction_id):
    marker = "class="
    if marker not in obstruction_id:
        raise SystemExit(f"rust obstruction has no class: {obstruction_id}")
    return obstruction_id.split(marker, 1)[1]


def cycle_parity(vertices):
    bit = 0
    signs = []
    for index in range(len(vertices)):
        u = vertices[index]
        v = vertices[(index + 1) % len(vertices)]
        found = None
        for a, b, sign in EDGES:
            if (a == u and b == v) or (a == v and b == u):
                found = sign
                break
        if found is None:
            raise SystemExit(f"missing edge {u}-{v}")
        signs.append(found)
        bit ^= found
    return bit, signs


def main():
    package = Path(__file__).resolve().parents[1]
    completed = subprocess.run(
        ["cargo", "run", "--quiet", "--bin", "_v0"],
        cwd=package,
        check=True,
        capture_output=True,
        text=True,
    )
    payload = json.loads(completed.stdout.strip().splitlines()[-1])
    observed_obstruction, obstruction_signs = cycle_parity((0, 1, 2))
    observed_distinction, distinction_signs = cycle_parity((0, 3, 4))
    if list(payload["obstruction_signs"]) != obstruction_signs:
        raise SystemExit("Rust obstruction edges are not the Python edge list")
    if list(payload["distinction_signs"]) != distinction_signs:
        raise SystemExit("Rust distinction edges are not the Python edge list")
    syndrome = syndrome_class(payload["obstruction_before"])
    independent = f"{observed_obstruction}{observed_distinction}"
    if syndrome != independent:
        raise SystemExit(
            f"syndrome {syndrome} is not the independent parities {independent}"
        )
    if observed_distinction != payload["distinction_before"]:
        raise SystemExit("independent distinction xor disagrees with the Rust report")
    if observed_distinction != payload["distinction_after"]:
        raise SystemExit("distinction changed")
    if payload["obstruction_before"] == payload["obstruction_after"]:
        raise SystemExit("obstruction did not change")
    if payload["h1_dimension"] <= 0:
        raise SystemExit("cycle space vanished")
    if not str(payload["phi_after"]).startswith("0+"):
        raise SystemExit("zero floor was reported without a residual")
    if payload["held_out_reuse_ops"] >= payload["uncrystallized_ops"]:
        raise SystemExit("held-out reuse was not cheaper")
    if payload["authority_effect"] is not None:
        raise SystemExit("authority effect was set")
    print(
        "python_observation "
        f"obstruction_xor={observed_obstruction} "
        f"distinction_xor={observed_distinction} "
        f"class_bits={syndrome} "
        f"independent_parities={independent} "
        f"class_equals_parities={syndrome == independent} "
        f"obstruction_before={payload['obstruction_before']} "
        f"obstruction_after={payload['obstruction_after']} "
        f"distinction_before={payload['distinction_before']} "
        f"distinction_after={payload['distinction_after']} "
        f"h1={payload['h1_dimension']} "
        f"phi_after={payload['phi_after']}"
    )


if __name__ == "__main__":
    sys.exit(main())
