"""Host Lean v4.33.1 compiler & axiom-audit verifier for OWE-200 Symbol-Game packets."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

LEAN_4_33_1 = Path(
    r"C:\Users\a343o\source\repos\.elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe"
)


def verify_run(run_dir: Path) -> int:
    resp_path = run_dir / "response.json"
    if not resp_path.is_file():
        print(f"Missing {resp_path}", file=sys.stderr)
        return 1

    data = json.loads(resp_path.read_text(encoding="utf-8"))
    lean_code = data.get("lean_code", "")
    candidate_path = run_dir / "Candidate.lean"
    candidate_path.write_text(lean_code, encoding="utf-8")

    # Static token fence: check forbidden `axiom ` declarations or `sorry` / `admit`
    forbidden_tokens = []
    for pat, label in [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\s+", "custom_axiom_decl"),
    ]:
        if re.search(pat, lean_code, flags=re.MULTILINE):
            forbidden_tokens.append(label)

    proc = subprocess.run(
        [str(LEAN_4_33_1), str(candidate_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )

    stdout = proc.stdout or ""
    stderr = proc.stderr or ""
    combined = (stdout + "\n" + stderr).strip()

    # Check #print axioms lines
    choice_leaks = []
    sorry_ax = False
    axiom_lines = []
    for line in combined.splitlines():
        if "depends on axioms:" in line or "does not depend on any axioms" in line:
            axiom_lines.append(line)
            if "Classical.choice" in line:
                choice_leaks.append(line)
            if "sorryAx" in line:
                sorry_ax = True

    passed = (
        proc.returncode == 0
        and not forbidden_tokens
        and not choice_leaks
        and not sorry_ax
        and len(axiom_lines) > 0
    )

    host_receipt = {
        "AuthorityEffect": "None",
        "compiler": str(LEAN_4_33_1),
        "lean_version": "4.33.1",
        "candidate_file": str(candidate_path),
        "exit_code": proc.returncode,
        "forbidden_source_tokens": forbidden_tokens,
        "choice_axiom_leaks": choice_leaks,
        "sorry_ax_detected": sorry_ax,
        "axiom_audit_lines": axiom_lines,
        "status": "PASS" if passed else "FAIL",
        "compiler_output": combined,
    }
    out_receipt = run_dir / "host_lean4331_receipt.json"
    out_receipt.write_text(json.dumps(host_receipt, indent=2), encoding="utf-8")

    print(f"Host Lean 4.33.1 Verdict: {host_receipt['status']} (exit={proc.returncode})")
    if axiom_lines:
        print("Axiom lines:")
        for al in axiom_lines:
            print("  " + al)
    if not passed:
        print("--- Compiler Output (first 40 lines) ---")
        for ln in combined.splitlines()[:40]:
            print(ln)
    return 0 if passed else 1


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("run_dir", type=Path)
    args = parser.parse_args()
    return verify_run(args.run_dir)


if __name__ == "__main__":
    sys.exit(main())
