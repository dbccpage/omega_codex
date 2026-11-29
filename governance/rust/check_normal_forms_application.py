"""Validate the six-form blocked application review without executing Rust."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
DEFAULT = ROOT / "governance/rust/records/src/checks/normal_forms/application_review.json"
# Independent identities for this fixed review. File hashes alone cannot distinguish
# the public checkers that share relational.rs or tower_forms.rs.
RELATIONAL_REFERENCE = ("domain_relational_reference", "relational_outputs_match_python")
FORMS_REFERENCE = ("domain_forms_reference", "forms_outputs_match_python")
FORM_BINDINGS = {
    "nf.classical.6nf": ("relational.rs", "check_6nf", RELATIONAL_REFERENCE),
    "nf.classical.sknf": ("relational.rs", "check_sknf", RELATIONAL_REFERENCE),
    "nf.classical.5nf": ("relational.rs", "check_5nf", RELATIONAL_REFERENCE),
    "nf.cochain.dhnf": ("tower_forms.rs", "verify_dhnf", FORMS_REFERENCE),
    "nf.recursion.asrf": ("asrf.rs", "verify_asrf", FORMS_REFERENCE),
    "nf.runtime.zfnf": ("tower_forms.rs", "verify_zfnf", FORMS_REFERENCE),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def local_file(relative):
    require(isinstance(relative, str), "path must be text")
    path = (ROOT / relative).resolve()
    require(path.is_relative_to(ROOT), f"path escapes repository: {relative}")
    require(path.is_file(), f"missing file: {relative}")
    return path


def check(policy):
    require(policy["schema_version"] == "omega.normal-forms-application-review.v1", "schema")
    require(policy["AuthorityEffect"] == "None", "authority")
    require(policy["hash_encoding"] == "utf8-lf", "hash encoding")
    require(re.fullmatch(r"[0-9a-f]{40}", policy["reviewed_revision"]) is not None, "revision")
    entries = policy["forms"]
    require(len(entries) == len(FORM_BINDINGS) and {e["id"] for e in entries} == FORM_BINDINGS.keys(), "six-form coverage")
    for entry in entries:
        label = entry["id"]
        module, symbol, (test_target, test_function) = FORM_BINDINGS[label]
        require(entry["status"] == "blocked_for_certification", f"{label}: eligibility change requires policy review")
        require(entry["proof_obligations"] == "open", f"{label}: proof obligation closed")
        require(bool(entry["gap"].strip()) and bool(entry["required"].strip()), f"{label}: missing rationale")
        for kind in ("source", "contract", "reference_test"):
            item = entry[kind]
            content = local_file(item["path"]).read_bytes().replace(b"\r\n", b"\n")
            require(hashlib.sha256(content).hexdigest() == item["sha256"], f"{label}: stale {kind}")
            text = content.decode("utf-8")
            if kind == "source":
                require(re.search(r"\bpub fn " + re.escape(item["symbol"]) + r"\b", text), f"{label}: missing symbol")
                require(item["path"] == f"code/rust/checks/normal_forms/domain/{module}"
                        and item["symbol"] == symbol, f"{label}: wrong source binding")
            if kind == "reference_test":
                require(Path(item["path"]).stem == item["target"], f"{label}: test target")
                pattern = r"#\[test\]\s*fn " + re.escape(item["function"]) + r"\b"
                require(re.search(pattern, text), f"{label}: missing test")
                require(item["path"] == f"code/rust/checks/normal_forms/tests/{test_target}.rs"
                        and item["function"] == test_function, f"{label}: wrong reference test binding")
            if kind == "contract":
                require(item["path"] == f"normal_forms/{label}.yaml", f"{label}: wrong contract path")
                require(re.search(r"(?m)^  id: " + re.escape(label) + r"\s*$", text), f"{label}: contract identity")
        history = local_file(entry["historical_record"])
        old_module = f"src/checks/normal_forms/src/domain/{module}"
        require(entry["historical_record"] == f"governance/rust/records/{old_module}/record.contract.score.yaml",
                f"{label}: wrong historical record")
        envelope = json.loads(history.read_bytes())
        subject = f"code/rust/{old_module}"
        require(envelope["artifact"] == subject and envelope["contract"]["artifact"]["path"] == subject,
                f"{label}: wrong historical subject")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--policy", type=Path, default=DEFAULT)
    args = parser.parse_args()
    try:
        check(json.loads(args.policy.read_text(encoding="utf-8")))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print("PASS: six blocked reviews match their sources, contracts and reference tests; no certification granted")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
