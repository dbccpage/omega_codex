"""Verify LLR imports, declaration owners, statements and transitive axiom sets.

Run after building the named targets in the root package. Use --baseline in a
cold checkout of the v2 tested commit to audit the original three modules.
"""

import argparse
import re
import subprocess
from pathlib import Path

if __package__:
    from .llr_differential import ROOT, lean
else:
    from .llr_differential import ROOT, lean

READOUT = "0.8.1.0.4.LastLiteralReportReadout"
CANONICAL = "0.8.1.0.5.LastLiteralCanonical"
SELECTION = "0.8.1.0.6.OccurrenceSelection"
APPEND = "0.8.1.0.7.LastLiteralAppend"


def lake_paths(*args):
    output = subprocess.check_output(["lake", "env", "lean", *args], cwd=ROOT, text=True)
    return [(ROOT / line).resolve(strict=True) for line in output.splitlines()]


def compiler_sources(entries):
    toolchain, = lake_paths("--print-prefix")
    init = toolchain / "src/lean/Init.lean"
    project = ROOT / "fm/lean"
    todo = list(entries)
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for dep in lake_paths("--src-deps", str(path)):
            if dep == init:
                continue
            if not dep.is_relative_to(project) or "Mathlib" in dep.parts:
                raise ValueError(f"Unexpected import from {path}: {dep}")
            todo.append(dep)
    return seen


def declarations(modules, entries):
    commands = ["import Lean", *(f"import Aleph.«{entry.stem}»" for entry in entries)]
    names = set()
    for module in sorted(modules):
        namespaces = []
        for line in module.read_text().splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
                namespaces.pop()
            decl = re.match(r"^(?:@\[[^\]]+\] )?(?:def|theorem|structure|abbrev) (\S+)", line)
            if not decl:
                continue
            name = ".".join([*namespaces, decl[1]])
            names.add(name)
            commands.extend([
                f"#check @{name}", f"#print axioms {name}",
                f"run_cmd do\n  unless (← Lean.findModuleOf? ``{name}) == "
                f'some `Aleph.«{module.stem}» do throwError "Wrong owner for {name}"',
            ])
    result = lean("\n".join(commands))
    reported = set()
    for name, axioms in re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        result, re.MULTILINE,
    ):
        if axioms and set(axioms.split(", ")) - {"propext", "Quot.sound"}:
            raise ValueError(f"{name}: {axioms}")
        reported.add(name)
    if names != reported:
        raise ValueError(f"Axiom census mismatch: {names ^ reported}")
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--baseline", action="store_true")
    scope.add_argument("--composition", action="store_true")
    args = parser.parse_args()
    base = ROOT / "fm/lean/Aleph"
    entries = [base / f"{READOUT}.lean"]
    if not args.baseline:
        entries.append(base / f"{CANONICAL}.lean")
    if args.composition:
        entries.extend(base / f"{target}.lean" for target in (SELECTION, APPEND))
    closure = compiler_sources(entries)
    modules = [path for path in closure if "LastLiteral" in path.name or path.stem == SELECTION]
    count = declarations(modules, entries)
    print(f"{len(closure)} project sources; toolchain boundary Init; "
          f"{count} declaration owners, types and axiom sets checked")


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main, keep_rc=False))
