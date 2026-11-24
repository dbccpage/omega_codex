"""Replay OWE-200 dependent-record projection using local, pinned Lean sources."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CENSUS = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def census(output):
    return {
        name: [x.strip() for x in deps.split(",") if x.strip()]
        for name, deps in CENSUS.findall(output)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_bin", type=Path, help="bin directory from the corrected Lean 4.33.1 release")
    parser.add_argument("lean4lean", type=Path, help="Lean4Lean source checkout")
    parser.add_argument("batteries", type=Path, help="Batteries source checkout")
    args = parser.parse_args()
    receipt = json.loads((HERE / "receipt.json").read_text())
    lean_bin = args.lean_bin.resolve()
    lean = lean_bin / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if receipt["corrected_kernel_commit"] not in version:
        raise SystemExit(f"Wrong compiler: {version}")

    with tempfile.TemporaryDirectory(prefix="owe200-record-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, PATH=f"{lean_bin}{os.pathsep}{os.environ['PATH']}", LEAN_PATH=tmp)

        def compile_module(name, data, flags=()):
            target = work / Path(*name.split(".")).with_suffix(".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            result = subprocess.run([lean, *flags, "-o", target.with_suffix(".olean"), target],
                                    cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                raise SystemExit(f"{name} failed\n{result.stdout}")
            return result.stdout

        for name, expected in receipt["upstream_git_blobs"].items():
            checkout = args.batteries if name.startswith("Batteries.") else args.lean4lean
            rel = Path(*name.split(".")).with_suffix(".lean")
            data = (checkout / rel).read_bytes()
            if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != expected:
                raise SystemExit(f"Upstream blob differs for {name}")
            compile_module(name, data)

        total = 0
        for module in receipt["project_modules"]:
            name = module["name"]
            data = (ROOT / module["source"]).read_bytes()
            if hashlib.sha256(data).hexdigest() != module["sha256"]:
                raise SystemExit(f"Source digest differs for {name}")
            output = compile_module(name, data, ["-DwarningAsError=true"])
            if "queries" in module:
                if census(output) != module["queries"]:
                    raise SystemExit(f"Reported dependencies differ for {name}\n{output}")
                total += len(module["queries"])
            if "observations" in module and output.splitlines() != module["observations"]:
                raise SystemExit(f"Native metadata observations differ\n{output}")

        for control in receipt["negative_controls"]:
            source = (ROOT / control["source"]).read_text()
            if source.count(control["replace"]) != 1:
                raise SystemExit(f"Control source changed: {control['name']}")
            altered = source.replace(control["replace"], control["with"])
            target = work / f"{control['name']}.lean"
            target.write_text(altered)
            run = subprocess.run([lean, target], cwd=work, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            start = altered[:altered.index(control["proof_start"])].count("\n") + 1
            end = altered[:altered.index(control["proof_end"], altered.index(control["proof_start"]))].count("\n") + 1
            errors = [int(n) for n in re.findall(r":(\d+):\d+: error", run.stdout)]
            if run.returncode == 0 or not any(start <= n < end for n in errors):
                raise SystemExit(f"Control did not fail in its designated proof: {control['name']}\n{run.stdout}")

        compile_module("PackedReview", receipt["driver_source"].encode(), ["-DwarningAsError=true"])
        subprocess.run([lean_bin / "leanchecker", "--fresh", "-v", "PackedReview"],
                       cwd=work, env=env, check=True)
    print(f"Verified {total} new dependency lists, native metadata and "
          f"{len(receipt['negative_controls'])} negative controls with {version}")


if __name__ == "__main__":
    main()
