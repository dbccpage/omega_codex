"""Statement digests of the PricedObservation module (Codex slice C, OBL-03).

AuthorityEffect: None. For every theorem the digest is the SHA-256 of the statement as
Lean prints it (`#check @name`); for every definition, structure and inductive it is the
SHA-256 of `#print name`. Proofs do not enter a theorem's digest; a definition's body does,
because the body is its meaning. EC-16b in anomalon reads this table by commit and digest.
A digest pins printed text under the pinned toolchain; it is not a proof of anything.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULE = "PricedObservation"
NAMESPACE = "OmegaCodex.PricedObservation"
SOURCE = ROOT / "lean4" / (MODULE + ".lean")
TABLE = ROOT / "docs" / "priced_observation_statement_digests.json"
MARK = "@@DECL "


def declarations(source):
    """Top-level declarations with full names, in source order."""
    stack, out = [], []
    for line in source.splitlines():
        m = re.match(r"^namespace\s+([\w.]+)", line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"^end\s+([\w.]+)", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = re.match(r"^(theorem|def|abbrev|structure|inductive)\s+([\w.]+)", line)
        if m:
            kind, name = m.groups()
            out.append((kind, ".".join(stack + [name])))
    return out


def lean_output(decls):
    lines = ["import " + MODULE, "set_option pp.fullNames true"]
    for kind, full in decls:
        lines.append('#eval IO.println "' + MARK + full + '"')
        lines.append(("#check @" if kind == "theorem" else "#print ") + full)
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-po-", dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "PricedObservationDigests.lean"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True,
                                text=True, encoding="utf-8", errors="strict")
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def table():
    build = subprocess.run(["lake", "build", MODULE], cwd=ROOT, capture_output=True,
                           text=True, encoding="utf-8", errors="replace")
    if build.returncode:
        raise RuntimeError(build.stdout + build.stderr)
    raw = SOURCE.read_bytes()
    decls = declarations(raw.decode("utf-8"))
    names = [full for _, full in decls]
    if not names or len(names) != len(set(names)):
        raise RuntimeError("Missing or duplicate declarations")
    chunks = output_chunks(lean_output(decls))
    if [name for name, _ in chunks] != names:
        raise RuntimeError("Lean output does not match the declaration list")
    rows = []
    for (kind, full), (_, text) in zip(decls, chunks):
        printed = " ".join(text.split())
        if not printed:
            raise RuntimeError("Empty Lean output for " + full)
        rows.append({"name": full, "kind": kind,
                     "sha256": hashlib.sha256(printed.encode("utf-8")).hexdigest()})
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT).decode("utf-8").strip()
    return {"AuthorityEffect": "None", "module": MODULE,
            "source": SOURCE.relative_to(ROOT).as_posix(),
            "source_sha256": hashlib.sha256(raw).hexdigest(),
            "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "lean_version": version,
            "method": "sha256 of whitespace-normalized `#check @name` (theorems) or `#print name` "
                      "(definitions) output, with pp.fullNames true",
            "declarations": rows}


def output_chunks(stdout):
    chunks, current = [], None
    for line in stdout.splitlines():
        if line.startswith(MARK):
            current = [line[len(MARK):], []]
            chunks.append(current)
        elif current is not None:
            current[1].append(line)
    return [(name, "\n".join(body)) for name, body in chunks]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Regenerate the stored table")
    mode.add_argument("--check", action="store_true", help="Compare with the stored table")
    args = parser.parse_args()
    fresh = table()
    if args.write:
        TABLE.write_text(json.dumps(fresh, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print("wrote " + TABLE.relative_to(ROOT).as_posix() + ": "
              + str(len(fresh["declarations"])) + " declarations")
    else:
        stored = json.loads(TABLE.read_text(encoding="utf-8"))
        for field in ("source_sha256", "toolchain", "declarations"):
            if stored.get(field) != fresh.get(field):
                print("statement digest mismatch: " + field, file=sys.stderr)
                sys.exit(1)
        print("statement digests match: " + str(len(fresh["declarations"])) + " declarations")
