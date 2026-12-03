"""Compare three Lean audit streams with the source-bound historical receipts."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_receipts(inputs):
    expected = {}
    for module, reference in inputs["receipts"].items():
        raw = subprocess.check_output(
            ["git", "show", inputs["baseline"] + ":" + reference["path"]], cwd=HERE
        )
        if digest(raw) != reference["sha256"]:
            raise ValueError(f"Historical receipt changed for {module}")
        receipt = json.loads(raw)
        if receipt["verified"] is not True or receipt["theorems_checked"] != len(receipt["dependencies"]):
            raise ValueError(f"Incomplete historical receipt for {module}")
        for short_name, axioms in receipt["dependencies"].items():
            expected[module, short_name] = sorted(axioms)
    return expected


def read_reports(path, expected):
    by_module = defaultdict(dict)
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        module, name = row["module"], row["name"]
        if name in by_module[module]:
            raise ValueError(f"Duplicate {module} theorem {name} in {path}")
        by_module[module][name] = row

    if set(by_module) != {module for module, _ in expected}:
        raise ValueError(f"Unexpected or missing module in {path}")
    matched = {}
    for module, short in sorted(expected):
        candidates = by_module[module]
        # The receipt calls the handwritten Perm.inj simply inj. Lean also generates Perm.mk.inj.
        if (module, short) == ("WitnessedDifference.LorentzSprinklingObstruction", "inj"):
            candidates = {k: v for k, v in candidates.items() if k == module + ".Perm.inj"}
        matches = [row for name, row in candidates.items() if name == short or name.endswith("." + short)]
        if len(matches) != 1:
            raise ValueError(f"Expected one {module}.{short} in {path}, found {len(matches)}")
        matched[module, short] = matches[0]
    return matched


def compare(left, right):
    out = {"axioms": [], "printed_types": [], "names": [], "visibility": []}
    for key, old in left.items():
        new = right[key]
        identity = {"module": key[0], "receipt_name": key[1]}
        for field, section in (("axioms", "axioms"), ("type", "printed_types"),
                               ("name", "names"), ("private", "visibility")):
            before, after = old[field], new[field]
            if field == "axioms":
                before, after = sorted(before), sorted(after)
            if before == after:
                continue
            if field == "type":
                before, after = digest(before.encode()), digest(after.encode())
            out[section].append({**identity, "before": before, "after": after,
                                 "private": old["private"]})
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline_433", "repair_433", "repair_436"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--require-compatible", action="store_true",
                        help="return failure for any 4.36 axiom, name, visibility, or printed-type change")
    args = parser.parse_args()
    inputs = json.loads((HERE / "inputs.json").read_bytes())
    expected = checked_receipts(inputs)
    original, repair, upgrade = (read_reports(path, expected) for path in
                                 (args.baseline_433, args.repair_433, args.repair_436))
    for key, row in original.items():
        if sorted(row["axioms"]) != expected[key]:
            raise ValueError(f"Baseline does not reproduce the receipt for {key}")
    port = compare(original, repair)
    if port["axioms"] or port["printed_types"] or port["visibility"] or any(
        not entry["private"] for entry in port["names"]
    ):
        raise ValueError("The source repair changed the pinned compiler's proof contract")
    upgrade_diff = compare(repair, upgrade)
    result = {"baseline": inputs["baseline"], "repair": inputs["repair"],
              "receipt_modules": len(inputs["receipts"]), "theorems": len(expected),
              "source_repair_on_4_33": port, "compiler_change_to_4_36": upgrade_diff}
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return int(args.require_compatible and any(upgrade_diff.values()))


if __name__ == "__main__":
    sys.exit(main())
