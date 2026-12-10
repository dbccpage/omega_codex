"""Reproduce the frozen Genesis observation contract in its own Lean package.

Run from fm/lean with
  python3 verification/check_genesis_observation.py /path/to/19L57G1
The source checkout or export must contain lean4 and the two research packages.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path


PIN = "f7bc4af97ed616c9f03c791dc038ae65146bd9ff"
PINNED = {
    "TREE_CONTRACT.json": "e215a8806804f56d5fda6ae7a961763893c29b2e",
    "lean/ResearchNativeBridge/Path.lean": "16b82caaa1bc23da0a981c9149d1b899998fb62a",
    "lean/ResearchNativeBridge/Passage.lean": "582a1c56f47f45fa9d09d1eba2b38ecf5e4b5fe1",
    "lean/ResearchNativeBridge/Sim.lean": "ff153a12928c8cbfc3932ed36e1b288d5e06a01c",
    "lean/ResearchNativeBridge/Observe.lean": "c8a9e005a83aea0300476fd87aa77c1b409f976b",
}


def reproduce(checkout, lake):
    native = checkout / "research/native_bridge"
    for name, expected in PINNED.items():
        data = (native / name).read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if blob != expected:
            raise ValueError(f"{name} differs from Genesis {PIN}")

    package = native / "lean"
    expected = set(json.loads((native / "TREE_CONTRACT.json").read_text())["axiom_declarations"])
    environment = os.environ.copy()
    environment["PATH"] = str(Path(lake).resolve().parent) + os.pathsep + environment["PATH"]
    subprocess.run([lake, "build", "+ResearchNativeBridge.AxiomReport"], cwd=package, env=environment, check=True)
    report = subprocess.check_output(
        [lake, "env", "lean", "ResearchNativeBridge/AxiomReport.lean"],
        cwd=package, env=environment, text=True,
    )
    reported = set(re.findall(r"^'(ResearchNativeBridge\.[^']+)' ", report, re.MULTILINE))
    if reported != expected or "sorryAx" in report:
        raise ValueError(f"axiom report disagrees with the frozen tree contract ({expected ^ reported})")
    examples = Path(__file__).resolve().with_name("GenesisObservation.lean")
    subprocess.run([lake, "env", "lean", str(examples)], cwd=package, env=environment, check=True)
    print(f"Genesis {PIN} reproduced the weak budget replay, faithful-observation obstruction, "
          f"and identity simulation. Checked {len(expected)} declared axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    arguments = parser.parse_args()
    try:
        reproduce(arguments.checkout.resolve(), arguments.lake)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"Genesis observation verification failed: {error}") from error
