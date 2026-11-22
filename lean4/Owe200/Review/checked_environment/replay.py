"""Replay the corrected declaration judgment and the five fork schemata."""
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
AXIOMS = re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")


def read_output(output):
    queries, observations = {}, []
    for line in output.splitlines():
        match = AXIOMS.fullmatch(line)
        if match:
            name, deps = match.groups()
            queries[name] = deps.split(", ") if deps else []
        elif line.strip():
            observations.append(line)
    return queries, observations


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("lean_bin", type=Path)
    cli.add_argument("lean4lean", type=Path)
    cli.add_argument("batteries", type=Path)
    args = cli.parse_args()
    receipt = json.loads((HERE / "receipt.json").read_text())
    for name, digest in receipt["review_file_sha256"].items():
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review file differs: {name}")
    lean_bin = args.lean_bin.resolve()
    lean = lean_bin / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if receipt["corrected_kernel_commit"] not in version:
        raise SystemExit(f"Incorrect compiler: {version}")

    with tempfile.TemporaryDirectory(prefix="owe200-environment-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, PATH=f"{lean_bin}{os.pathsep}{os.environ['PATH']}", LEAN_PATH=tmp)

        def invoke(argv):
            return subprocess.run(argv, cwd=work, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        def compile_module(name, data, flags=()):
            src = work / Path(*name.split(".")).with_suffix(".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(data)
            result = invoke([lean, *flags, "-o", src.with_suffix(".olean"), src])
            if result.returncode:
                raise SystemExit(f"{name} failed\n{result.stdout}")
            return result.stdout

        for name, digest in receipt["upstream_git_blobs"].items():
            repo = args.batteries if name.startswith("Batteries.") else args.lean4lean
            rel = Path(*name.split(".")).with_suffix(".lean")
            data = (repo / rel).read_bytes()
            if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != digest:
                raise SystemExit(f"Upstream source differs: {rel}")
            compile_module(name, data)

        counted = 0
        for module in receipt["project_modules"]:
            src = ROOT / module["source"]
            data = src.read_bytes()
            if hashlib.sha256(data).hexdigest() != module["sha256"]:
                raise SystemExit(f"Project source differs: {src}")
            output = compile_module(module["name"], data, ["-DwarningAsError=true"])
            if "queries" in module:
                queries, observations = read_output(output)
                if queries != module["queries"] or observations != module["observations"]:
                    raise SystemExit(f"Output differs for {module['name']}\n{output}")
                counted += len(queries)

        for control in receipt["negative_controls"]:
            source = (ROOT / control["source"]).read_text()
            before = control["original"]
            if source.count(before) != 1:
                raise SystemExit(f"Control input differs: {control['module']}")
            altered = source.replace(before, control["mutation"])
            start = altered.index(control["proof_start"])
            end = altered.index(control["proof_end"], start)
            start_line = altered.count("\n", 0, start) + 1
            end_line = altered.count("\n", 0, end) + 1
            path = work / f"{control['module']}.lean"
            path.write_text(altered)
            run = invoke([lean, path])
            errors = [int(line) for line in re.findall(r":(\d+):\d+: error", run.stdout)]
            if run.returncode == 0 or not any(start_line <= line < end_line for line in errors):
                raise SystemExit(f"Expected proof failure in {control['module']}\n{run.stdout}")

        compile_module("EnvironmentReview", receipt["driver_source"].encode(), ["-DwarningAsError=true"])
        fresh = invoke([lean_bin / "leanchecker", "--fresh", "-v", "EnvironmentReview"])
        if fresh.returncode:
            raise SystemExit(fresh.stdout)
        print(fresh.stdout.rstrip())
    print(f"Verified {counted} dependency lists, the native observations and "
          f"{len(receipt['negative_controls'])} negative controls with {version}")


if __name__ == "__main__":
    main()
