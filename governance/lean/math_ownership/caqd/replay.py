"""Replay the six canonical CAQD modules and their reviewed theorem evidence."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MATH = ROOT / "fm/lean/Math"
PACKAGE = Path("ProjectionObstruction/CAQD")
NAMESPACE = "ProjectionObstruction.CAQD."
MODULES = ("Core", "Duhamel", "LocalDecomposition", "ErrorBound", "ShortTimeRate", "AxiomAudit")
HISTORY = ROOT / "dag/derivations/03_finite_obstruction/evidence/lean_receipts"
# SHA-256 of the five historical receipt files at 30f151150780ac0669f06fff0af41d65627da3ae.
RECEIPT_SHA256 = {
    "po_caqd_core_verification.json": "138600d315d76caae310ac5163b53f00c57e6618f20002c254c1da3db0451be9",
    "po_caqd_duhamel_verification.json": "0cf67056999440b01794828b75fa6148c18ab971d2fb0dbecf9de3e09d644363",
    "po_caqd_local_decomposition_verification.json": "fc7fd2ea1e0bcf41fd7eeab30f91eeb999b4cd3e700361dfabb7699689d7b123",
    "po_caqd_error_bound_verification.json": "d423e6db086c3b3cea616b028ef9b6b9ab99d1f2ffff4278c4577e879a95fa02",
    "po_caqd_short_time_rate_verification.json": "13845cb1d34ba306d89aed9c4aac5af1e340cbf6547351142f70fc3d57f4b8b3",
}


def reviewed_sources():
    rows = {}
    for table in ("reviews.tsv", "reviews/projection-obstruction.tsv"):
        with (HERE.parent / table).open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if row["path"].startswith("lean4/ProjectionObstruction/CAQD/"):
                    if row["path"] in rows:
                        raise ValueError(f"Duplicate ownership row for {row['path']}")
                    rows[row["path"]] = row
    sources, evidence, theorems = {}, {}, {}
    closure, direct = {}, {}
    for module in MODULES:
        path = PACKAGE / (module + ".lean")
        old_path = "lean4/" + path.as_posix()
        row = rows[old_path]
        source = MATH / path
        if source.is_symlink() or not source.is_file():
            raise ValueError(f"{source} must be a regular Lean source")
        raw = source.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != row["sha256"]:
            raise ValueError(f"{path} differs from its reviewed source")
        sources[module] = raw
        evidence[module] = {"sha256": digest, "source": "fm/lean/Math/" + path.as_posix()}
        if module == "AxiomAudit":
            continue
        prior = ROOT / row["evidence"]
        if prior.parent != HISTORY:
            raise ValueError(f"{path} has no CAQD theorem receipt")
        body = prior.read_bytes()
        receipt_sha = hashlib.sha256(body).hexdigest()
        if receipt_sha != RECEIPT_SHA256.get(prior.name):
            raise ValueError(f"Historical receipt differs from its pinned evidence: {prior.name}")
        receipt = json.loads(body)
        if (receipt["verified"] is not True or receipt["source"] != old_path
                or receipt["source_sha256"] != digest or receipt["import_closure"] != closure
                or receipt["direct_imports"] != direct or receipt["theorems_checked"] != len(receipt["dependencies"])):
            raise ValueError(f"Source or import evidence does not match {prior.name}")
        evidence[module]["earlier_receipt"] = row["evidence"]
        evidence[module]["earlier_receipt_sha256"] = receipt_sha
        prefix = NAMESPACE + ("OperatorSpace." if module == "Core" else "")
        for name, axioms in receipt["dependencies"].items():
            if not set(axioms) <= set(receipt["allowed_axioms"]):
                raise ValueError(f"{name} exceeds the recorded axiom allowance")
            theorems[prefix + name] = sorted(axioms)
        direct = {old_path: digest}
        closure.update(direct)
    return sources, evidence, theorems


def command(argv, directory, env, **kwargs):
    result = subprocess.run(argv, cwd=directory, env=env, capture_output=True,
                            encoding="utf-8", check=False, **kwargs)
    if result.returncode:
        raise ValueError(f"{' '.join(map(str, argv))}\n{result.stdout}{result.stderr}")
    return result.stdout


def axiom_report(output):
    dependencies = {}
    for line in output.splitlines():
        message = json.loads(line)
        text = message["data"]
        if message["severity"] != "information":
            raise ValueError(text)
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text)
        if not match or match[1] in dependencies:
            raise ValueError(f"Unexpected axiom diagnostic: {text}")
        dependencies[match[1]] = sorted(match[2].split(", ")) if match[2] else []
    return dependencies


def replay(lean, sources, theorems):
    executable = shutil.which(lean)
    if executable is None:
        raise ValueError(f"Lean executable not found: {lean}")
    lean = os.path.abspath(executable)
    with tempfile.TemporaryDirectory(prefix="omega-caqd-") as temporary:
        stage = Path(temporary)
        (stage / PACKAGE).mkdir(parents=True)
        env = {k: v for k, v in os.environ.items() if k not in {"LEAN_SYSROOT", "LEAN_SRC_PATH"}}
        env["LEAN_PATH"] = str(stage)
        paths = [PACKAGE / (name + ".lean") for name in MODULES]
        for module, path in zip(MODULES, paths):
            (stage / path).write_bytes(sources[module])
        version = command([lean, "--version"], stage, env).strip()
        headers = json.loads(command([lean, "--deps-json", "--stdin"], stage, env,
                                     input="".join(p.as_posix() + "\n" for p in paths)))["imports"]
        if len(headers) != len(paths):
            raise ValueError("Incomplete Lean import inventory")
        audit = {}
        for i, (path, header) in enumerate(zip(paths, headers)):
            imports = {item["module"] for item in header["result"]["imports"]}
            expected = {"Init"} | ({NAMESPACE + MODULES[i - 1]} if i else set())
            if header["errors"] or imports != expected:
                raise ValueError(f"{path}: unexpected imports {imports}")
            out = command([lean, "--json", "-o", path.with_suffix(".olean"), path], stage, env)
            printed = axiom_report(out)
            if MODULES[i] == "AxiomAudit":
                audit = printed
            elif printed:
                raise ValueError(f"{path} has unexpected axiom queries")
        expected_audit = re.findall(rb"^#print axioms ([\w.]+)$", sources["AxiomAudit"], re.MULTILINE)
        if not expected_audit or len(audit) != len(expected_audit) or audit != {
                name.decode(): theorems[name.decode()] for name in expected_audit}:
            raise ValueError("AxiomAudit differs from the five theorem receipts")
        probe = stage / "Check.lean"
        probe.write_text("import " + NAMESPACE + "AxiomAudit\n" +
                         "".join(f"#print axioms {name}\n" for name in sorted(theorems)), encoding="utf-8")
        observed = axiom_report(command([lean, "--json", probe], stage, env))
        if observed != theorems:
            raise ValueError(f"{version}: axiom sets differ from the reviewed theorem receipts: {observed}")
        return {"compiler": version, "modules_compiled": len(paths), "audit_queries": len(audit),
                "theorems_checked": len(observed)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="append", required=True, help="Lean executable; repeat for each version")
    args = parser.parse_args()
    sources, evidence, expected = reviewed_sources()
    runs = [replay(lean, sources, expected) for lean in args.lean]
    print(json.dumps({"canonical_modules_in_import_order": list(evidence), "modules": evidence,
                      "theorem_axioms": expected, "replays": runs}, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError) as error:
        sys.exit(str(error))
