"""Audit the declared exports of a reviewed OWE-200 candidate with Lean 4.33.1."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


EXPORT = re.compile(r"([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?: \(Type-valued definition\))?")
AUDIT = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])")
ALLOWED = {"propext", "Quot.sound"}


def verify_run(run_dir: Path, lean: str = "lean", receipt_path: Path | None = None) -> int:
    receipt_path = receipt_path or run_dir / "host_lean4331_receipt.json"
    response = json.loads((run_dir / "response.json").read_text(encoding="utf-8"))
    source = response["lean_code"]
    exports = response["expected_theorems"]
    if not isinstance(source, str) or not source.strip() or not isinstance(exports, list) or not exports:
        raise ValueError("candidate source and expected_theorems are required")
    names = []
    for name in exports:
        match = EXPORT.fullmatch(name) if isinstance(name, str) else None
        if not match or match[1] in names:
            raise ValueError(f"invalid or duplicate export {name!r}")
        names.append(match[1])

    binary = shutil.which(lean)
    if binary is None:
        raise ValueError("Lean 4.33.1 is required. Specify its executable with --lean.")
    version = subprocess.check_output([binary, "--version"], text=True, timeout=30).strip()
    if not re.search(r"\bversion 4\.33\.1(?=[,) ])", version):
        raise ValueError(f"expected Lean 4.33.1, found {version}")
    if receipt_path.exists():
        raise FileExistsError(f"receipt already exists: {receipt_path}. Use --receipt-out for a replay.")

    candidate = run_dir / "Candidate.lean"
    if candidate.exists():
        if candidate.read_text(encoding="utf-8") != source.replace("\r\n", "\n"):
            raise ValueError(f"existing candidate differs from response: {candidate}")
    else:
        with candidate.open("x", encoding="utf-8", newline="") as output:
            output.write(source)

    # Keep candidate diagnostics separate from the host's own export queries.
    failures = []
    audits = {}
    diagnostic = ""
    if re.search(r"\b(?:sorry|admit)\b|^\s*axiom\s+", source, re.MULTILINE):
        failures.append("forbidden proof source token")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Candidate.lean").write_text(source, encoding="utf-8")
        env = {**os.environ, "LEAN_PATH": str(work)}
        if not failures:
            deps = subprocess.run([binary, "--deps", "Candidate.lean"], cwd=work, env=env,
                                  capture_output=True, text=True, timeout=30)
            prefix = subprocess.check_output([binary, "--print-prefix"], text=True, timeout=30).strip()
            expected_init = (Path(prefix) / "lib/lean/Init.olean").resolve()
            imports = {Path(line).resolve() for line in deps.stdout.splitlines() if line.strip()}
            if deps.returncode or imports != {expected_init}:
                failures.append("expected only Init as a direct dependency")
                diagnostic += deps.stdout + deps.stderr
        if not failures:
            compile_result = subprocess.run(
                [binary, "-o", "Candidate.olean", "Candidate.lean"], cwd=work, env=env,
                capture_output=True, text=True, timeout=180,
            )
            diagnostic = compile_result.stdout + compile_result.stderr
            if compile_result.returncode:
                failures.append("candidate did not compile")
        if not failures:
            (work / "Audit.lean").write_text(
                "import Candidate\n" + "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8"
            )
            result = subprocess.run([binary, "Audit.lean"], cwd=work, env=env, capture_output=True, text=True, timeout=180)
            diagnostic += result.stdout + result.stderr
            for line in result.stdout.splitlines():
                match = AUDIT.fullmatch(line.strip())
                if match:
                    name, axioms = match.groups()
                    if name in audits or name not in names:
                        failures.append(f"unexpected audit for {name}")
                    audits[name] = [x.strip() for x in axioms.split(",")] if axioms else []
            if result.returncode or set(audits) != set(names):
                failures.append("compiler did not audit every expected export")
            if any(set(deps) - ALLOWED for deps in audits.values()):
                failures.append("export uses an axiom outside the packet terms")
    receipt = {
        "AuthorityEffect": "None", "compiler": binary, "lean_version": version,
        "candidate_sha256": hashlib.sha256(source.encode()).hexdigest(), "expected_theorems": names,
        "export_axioms": audits, "failures": failures, "status": "FAIL" if failures else "PASS",
        "compiler_output": diagnostic,
    }
    with receipt_path.open("x", encoding="utf-8") as out:
        json.dump(receipt, out, indent=2)
    print(f"Host Lean 4.33.1 verdict {receipt['status']} ({receipt_path})")
    return int(bool(failures))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("run_dir", type=Path)
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    parser.add_argument("--receipt-out", type=Path, help="fresh path for a replay receipt")
    args = parser.parse_args()
    try:
        return verify_run(args.run_dir, args.lean, args.receipt_out or args.run_dir / "host_lean4331_receipt.json")
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        print(exc, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
