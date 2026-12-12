"""Match current scientific sources to their previously compiled declarations.

The Born representation uses normalization at the unit, positivity on effects, and
additivity when both summands and their sum are effects. The normalized state gives
back the valuation on those effects. The nine-ray estimate bounds reconstructed
quadratic values at a nonzero ray under nine supplied error bounds. Identification
with the actual ray function uses the quadratic model-class hypothesis.
"""

import hashlib
import json
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
SCIENCE = Path("fm/lean/Sciences/Physics/Quantum")
PAPER = Path("atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/lean4")
RECEIPTS = Path("dag/derivations/evidence/lean_receipts")
GLEASON_RUN = RECEIPTS / "gleason_lean_audit_replay_2026_11_17b"
BORN_SYMBOLS = ("born_representation", "born_rule", "density_is_state", "state_valuation_correspondence")
GLEASON_SYMBOLS = (
    "decodeNineRayProfile_quadRay", "quadratic_fibreConstant_nineRayProfile",
    "exoticQi3_aliases_maximallyMixed_on_witness_111", "tomography_coeffNorm_sub_le",
    "tomography_quadRay_error_le", "tomography_trace_error_le",
)
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def read(path: Path) -> bytes:
    file = ROOT / path
    if file.is_file():
        return file.read_bytes()
    # Only use the index for a tracked paper or receipt deliberately omitted by sparse checkout.
    flags = subprocess.run(["git", "ls-files", "-t", "--", str(path)], cwd=ROOT,
                           check=True, capture_output=True, text=True).stdout
    if flags.startswith("S "):
        return subprocess.check_output(["git", "show", ":" + path.as_posix()], cwd=ROOT)
    raise FileNotFoundError(file)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: bool, description: str) -> None:
    if not condition:
        raise ValueError(description)


def verify() -> None:
    born_bytes = read(SCIENCE / "BornHermitianTraceRepresentation.lean")
    gleason_bytes = read(SCIENCE / "GleasonContinuumShadow.lean")
    require(born_bytes == read(PAPER / "BornHermitianTraceRepresentation.lean"), "Born source differs between hosts")
    require(gleason_bytes == read(PAPER / "GleasonContinuumShadow.lean"), "Gleason source differs between hosts")
    manifest = json.loads(read(PAPER / "lake-manifest.json"))
    mathlib = next(package["rev"] for package in manifest["packages"] if package["name"] == "mathlib")
    toolchain = read(PAPER / "lean-toolchain").decode().strip()

    campaign = json.loads(read(RECEIPTS / "lean_replay_campaign_finite_qm_core.json"))["lean_replay"]
    require(mathlib == campaign["mathlib_source_sha"], "Born receipt has a different Mathlib revision")
    version = re.search(r"Lean \(version ([^,]+),", campaign["lean_version"])
    require(version is not None and "leanprover/lean4:v" + version[1] == toolchain, "Born compiler revision differs")
    module = next(row for row in campaign["results"] if row["module"] == "BornHermitianTraceRepresentation")
    require(module["sha256"] == digest(born_bytes) == module["sha256_after_build"], "Born source differs from its build")
    require(module["built_successfully"] and module["source_unchanged_during_build"]
            and module["exit_code"] == 0 and module["axiom_audit_passed"]
            and module["admission_scan_passed"], "The Born build or its admission audit failed")
    for name in BORN_SYMBOLS:
        symbol = "BornFinite.HermitianCarrier." + name
        require(symbol in module["cited_symbols"] and symbol in module["axioms"], f"Missing Born receipt for {symbol}")
        require(module["cited_resolution"][symbol] == [symbol], f"Ambiguous Born resolution for {symbol}")
        audit = re.search(rf"^AX\t{re.escape(symbol)}\t{re.escape(symbol)}\t\[([^]]*)\]$",
                          module["axiom_audit_output"], re.MULTILINE)
        require(audit is not None, f"Missing Born kernel output for {symbol}")
        axioms = {a.strip() for a in audit[1].split(",") if a.strip()}
        require(axioms == set(module["axioms"][symbol]) and axioms <= PERMITTED_AXIOMS,
                f"Unexpected axiom for {symbol}")

    replay = json.loads(read(GLEASON_RUN / "replay.json"))
    require(replay["all_passed"] and not replay["errors"], "The Gleason replay failed")
    inputs = {
        (SCIENCE / "GleasonContinuumShadow.lean").as_posix(): digest(gleason_bytes),
        "lean4/lake-manifest.json": digest(read(PAPER / "lake-manifest.json")),
        "lean4/lean-toolchain": digest(read(PAPER / "lean-toolchain")),
    }
    for path, source_hash in inputs.items():
        require(replay["inputs_before"][path] == source_hash == replay["inputs_after"][path],
                f"Gleason input differs from its build: {path}")
    steps = {step["name"]: step for step in replay["steps"]}
    for name, expected in (("lake_build", 0), ("lean_output", 0), ("verify", 0), ("sorry_ax", 1), ("missing_report", 1)):
        step = steps[name]
        require(step["returncode"] == expected, f"Unexpected result for {name}")
        output = step["stdout"]
        require(digest(read(GLEASON_RUN / output["path"])) == output["sha256"], f"Changed output for {name}")
    output = read(GLEASON_RUN / steps["lean_output"]["stdout"]["path"]).decode()
    for name in GLEASON_SYMBOLS:
        symbol = "BornFinite.ContinuumShadow." + name
        result = re.search(rf"'{re.escape(symbol)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", output)
        require(result is not None, f"Missing Gleason kernel output for {symbol}")
        axioms = {a.strip() for a in (result[1] or "").split(",") if a.strip()}
        require(axioms <= PERMITTED_AXIOMS, f"Unexpected axiom for {symbol}")
    print(f"Matched {len(BORN_SYMBOLS)} Born and {len(GLEASON_SYMBOLS)} Gleason declarations to recorded kernel output.")
    print(f"Scientific profile {toolchain} with Mathlib {mathlib}.")


if __name__ == "__main__":
    verify()
