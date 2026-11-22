"""Rebuild and kernel-check the OWE-200 typed-equality soundness review."""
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
RENAMES = {
    "ite_eq_left": "if_pos",
    "ite_eq_right": "if_neg",
    "dite_eq_left": "dif_pos",
    "dite_eq_right": "dif_neg",
}
NAMES = re.compile(rb"\b(?:" + b"|".join(key.encode() for key in RENAMES) + rb")\b")
QUERY = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def source_for_compiler(data):
    return NAMES.sub(lambda match: RENAMES[match[0].decode()].encode(), data)


def check_hash(data, digest, label):
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"SHA-256 differs for {label}")


def audit(output):
    queries, observations = {}, []
    for line in output.splitlines():
        if match := QUERY.fullmatch(line):
            name, dependencies = match.groups()
            if name in queries:
                raise SystemExit(f"Repeated dependency query for {name}")
            queries[name] = dependencies.split(", ") if dependencies else []
        elif line.strip():
            observations.append(line)
    return queries, observations


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("lean_bin", type=Path)
    for name in ("lean4lean", "batteries", "conleche"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    receipt = json.loads((HERE / "receipt.json").read_bytes())
    for name, expected in receipt["review_file_sha256"].items():
        check_hash((HERE / name).read_bytes(), expected, name)
    lean_bin = args.lean_bin.resolve()
    lean = lean_bin / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if receipt["corrected_kernel_commit"] not in version:
        raise SystemExit(f"Incorrect compiler: {version}")
    roots = {"Lean4Lean": args.lean4lean, "Batteries": args.batteries, "ConLeche": args.conleche}
    counted = 0
    with tempfile.TemporaryDirectory(prefix="owe200-soundness-") as directory:
        work = Path(directory)
        env = dict(os.environ, PATH=f"{lean_bin}{os.pathsep}{os.environ['PATH']}", LEAN_PATH=directory)

        def invoke(argv):
            return subprocess.run(argv, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)

        def compile_module(name, data, flags=()):
            rel = Path(*name.split(".")).with_suffix(".lean")
            src = work / rel
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(data)
            result = invoke([lean, *flags, "-o", src.with_suffix(".olean"), rel])
            if result.returncode:
                raise SystemExit(f"{name} failed\n{result.stdout}")
            return result.stdout

        for name, digest in receipt["upstream_git_blobs"].items():
            package = name.partition(".")[0]
            rel = Path(*name.split(".")).with_suffix(".lean")
            data = (roots[package] / rel).read_bytes()
            if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != digest:
                raise SystemExit(f"Upstream Git blob differs for {name}")
            if package == "ConLeche":
                data = source_for_compiler(data)
                check_hash(data, receipt["conleche_compiled_sha256"][name], name)
            compile_module(name, data)

        flags = ["-DwarningAsError=true"]
        for module in receipt["project_modules"]:
            data = (ROOT / module["source"]).read_bytes()
            check_hash(data, module["sha256"], module["source"])
            output = compile_module(module["name"], data, flags)
            if "queries" in module:
                if audit(output) != (module["queries"], module["observations"]):
                    raise SystemExit(f"Audit differs for {module['name']}\n{output}")
                counted += len(module["queries"])

        for control in receipt["negative_controls"]:
            source = (ROOT / control["source"]).read_text()
            before = control["original"]
            if source.count(before) != 1:
                raise SystemExit(f"Control input differs for {control['module']}")
            altered = source.replace(before, control["mutation"])
            start = altered.index(control["proof_start"])
            end = altered.index(control["proof_end"], start)
            low = altered.count("\n", 0, start) + 1
            high = altered.count("\n", 0, end) + 1
            path = work / (control["module"] + ".lean")
            path.write_text(altered)
            run = invoke([lean, path])
            errors = map(int, re.findall(r":(\d+):\d+: error", run.stdout))
            if run.returncode == 0 or not any(low <= line < high for line in errors):
                raise SystemExit(f"Expected a proof or observation failure in {path.name}\n{run.stdout}")

        compile_module("SoundnessReview", receipt["driver_source"].encode(), flags)
        fresh = invoke([lean_bin / "leanchecker", "--fresh", "-v", "SoundnessReview"])
        if fresh.returncode:
            raise SystemExit(fresh.stdout)
        print(fresh.stdout.strip())
    print(f"Verified {counted} dependency lists, the corrected native observations and "
          f"{len(receipt['negative_controls'])} negative controls with {version}")


if __name__ == "__main__":
    main()
