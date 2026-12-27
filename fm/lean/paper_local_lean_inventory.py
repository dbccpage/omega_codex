#!/usr/bin/env python3
"""Inventory every atlas/papers/**/*.lean in a checked-out repository.

Strict shim = comments + import commands only. Re-exports and audit modules
are classified separately; everything else is counted as a non-shim.
Candidate owners are NOT asserted to be equivalent without signature and
axiom audits. Does not edit repository files unless --csv is provided.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPERS = ROOT / "atlas" / "papers"
ALEPH = ROOT / "fm" / "lean" / "Aleph"

# Source-checked explicit owners, not heuristic filename matches.
OWNERS = {
    "atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/9.0.PhysicsAscent.lean": "fm/lean/Aleph/PhysicsAscent.lean",
    "atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.3.IrLedgerCore.lean": "fm/lean/Aleph/IrLedgerCore.lean",
    "atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.4.IrLedgerCounterexamples.lean": "fm/lean/Aleph/IrLedgerCounterexamples.lean",
    "atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics/lean4/HamiltonJacobi.lean": "fm/lean/Aleph/HamiltonJacobi.lean",
    "atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics/lean4/AlephPhysics.lean": "fm/lean/Aleph/AlephPhysics.lean",
    "atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/TwoShips.lean": "fm/lean/Aleph/TwoShipMemory.lean (interface imports multiple owners)",
    "atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/lean4/HadamardGate.lean": "fm/lean/Aleph/HadamardGate.lean",
    "atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/lean4/UniqueMarkQuery.lean": "fm/lean/Aleph/UniqueMarkQuery.lean",
    "atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/lean4/UnorderedPairs.lean": "fm/lean/Aleph/UnorderedPairs.lean",
}


def strip_comments(src: str) -> str:
    """Remove nested Lean block comments and line comments outside strings."""
    out: list[str] = []
    i, depth, quoted = 0, 0, False
    while i < len(src):
        pair = src[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if quoted:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < len(src):
                i += 1
                out.append(src[i])
            elif src[i] == '"':
                quoted = False
            i += 1
        elif pair == "/-":
            depth = 1
            i += 2
        elif pair == "--":
            i = src.find("\n", i)
            if i < 0:
                break
        else:
            quoted = src[i] == '"'
            out.append(src[i])
            i += 1
    return "".join(out)


def classify(src: str) -> tuple[str, list[str]]:
    code = strip_comments(src)
    lines = [line.strip() for line in code.splitlines() if line.strip()]
    imports = [line[7:].strip() for line in lines if line.startswith("import ")]
    if lines and all(line.startswith("import ") for line in lines):
        return "IMPORT_ONLY_SHIM", imports
    if lines and all(line.startswith(("import ", "export ", "namespace ", "end ")) for line in lines):
        return "REEXPORT_INTERFACE", imports
    if lines and all(line.startswith(("import ", "#print axioms ")) for line in lines):
        return "AXIOM_AUDIT", imports
    return "NON_SHIM", imports


def candidate_owner(path: Path, imports: list[str]) -> tuple[str, str]:
    relative = path.relative_to(ROOT).as_posix()
    if relative in OWNERS:
        return OWNERS[relative], "PINNED_SOURCE_CROSSWALK"
    if any(name == "Mathlib" or name.startswith("Mathlib.") for name in imports):
        return "fm/lean/Math/ (specialized, exact owner OPEN)", "MATHLIB_SEPARATION_REQUIRED"
    proposed = ALEPH / path.name
    if proposed.exists():
        return proposed.relative_to(ROOT).as_posix(), "NAME_MATCH_ONLY__COMPARE_SIGNATURES"
    return "OPEN", "UNASSIGNED"


def run() -> tuple[list[dict[str, str]], dict]:
    rows: list[dict[str, str]] = []
    for path in sorted(PAPERS.rglob("*.lean")):
        try:
            src = path.read_text(encoding="utf-8-sig")
        except UnicodeError:
            rows.append(dict(path=path.relative_to(ROOT).as_posix(),
                status="UNREADABLE", owner="OPEN", owner_status="UNREADABLE", imports=""))
            continue
        status, imports = classify(src)
        owner, owner_status = candidate_owner(path, imports)
        rows.append(dict(path=path.relative_to(ROOT).as_posix(), status=status,
            owner=owner, owner_status=owner_status, imports="; ".join(imports)))
    by_status = Counter(row["status"] for row in rows)
    by_band = Counter(row["path"].split("/")[2] for row in rows)
    summary = {
        "tracked_or_worktree_lean_files": len(rows),
        "counts_by_status": dict(sorted(by_status.items())),
        "remaining_non_import_only": len(rows) - by_status["IMPORT_ONLY_SHIM"],
        "implementation_or_unclassified": by_status["NON_SHIM"] + by_status["UNREADABLE"],
        "counts_by_paper_band": dict(sorted(by_band.items())),
        "scope": "all files visible in local atlas/papers (includes historical copies)",
        "warning": "OWNERS and filename collisions are routing hints, not equivalence proofs",
    }
    return rows, summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--csv", type=Path, help="Write full row-level inventory here")
    args = parser.parse_args()
    rows, summary = run()
    if args.csv is not None:
        with args.csv.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=["path", "status", "owner", "owner_status", "imports"])
            writer.writeheader()
            writer.writerows(rows)
    print(json.dumps(summary, indent=2))
