"""Build a scoped LeanGraph and DuplicateDecls audit of the Aleph IR sources."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from .inventory import canon_module, components_from_relpath, display_module, parse_imports

PACKAGE = Path(__file__).resolve().parents[1]
TOOLS = PACKAGE / "declaration_tools"
TOOLCHAIN = "4.35.0"
SCHEMA = "aleph-ir-declaration-audit/v1"
ENTRYPOINTS = {"lean.DemandCheck", "lean.ExportIR"}
PROBES = {"graph": "GraphAuditProbe", "duplicates": "DuplicateAuditProbe"}


@dataclass(frozen=True)
class Source:
    path: Path
    module: str
    category: str
    sha256: str
    imports: tuple[str, ...]


def discover(root: Path) -> list[Source]:
    """Inventory the source tree, separating evidence and test environments."""
    sources = []
    for directory, subdirs, files in os.walk(root):
        subdirs[:] = sorted(d for d in subdirs if not d.startswith(".") and d != TOOLS.name)
        for file in sorted(files):
            if not file.endswith(".lean"):
                continue
            path = (Path(directory) / file).relative_to(root)
            if path.parts[:2] == ("pilot", "evidence"):
                category = "historical"
            elif path.parts[0] == "tests":
                category = "fixture"
            else:
                category = "live"
            contents = (root / path).read_bytes()
            components = components_from_relpath(path.as_posix())
            if any(re.search(r"[«»\r\n]", part) for part in components):
                raise ValueError(f"Cannot quote module name for {path}")
            module = display_module(components)
            imports = tuple(sorted({canon_module(name) for name in parse_imports(contents.decode())}))
            sources.append(Source(path, module, category, hashlib.sha256(contents).hexdigest(), imports))
    return sources


def audit_groups(sources: list[Source]) -> list[tuple[str, list[str]]]:
    """Audit each compatible module environment without co-importing the two mains."""
    common = sorted(s.module for s in sources if s.category == "live" and s.module not in ENTRYPOINTS)
    groups = [(f"live:{s.module}", [*common, s.module]) for s in sources if s.module in ENTRYPOINTS]
    if not groups and common:
        groups.append(("live", common))
    fixtures = sorted(s.module for s in sources if s.category == "fixture")
    if fixtures:
        groups.append(("fixtures", fixtures))
    groups.extend((f"historical:{s.module}", [s.module]) for s in sources if s.category == "historical")
    return groups


def _run(args: list[str], *, cwd: Path, env: dict[str, str], timeout: float):
    try:
        return subprocess.run(args, cwd=cwd, env=env, text=True, encoding="utf-8",
                              errors="replace", capture_output=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"{Path(args[0]).name} exceeded {timeout:g}s") from exc


def _diagnostic(result: subprocess.CompletedProcess, scratch: Path) -> str:
    return (result.stdout + result.stderr).replace(str(scratch), "<audit>").strip()[:5000]


def _build_sources(sources: list[Source], root: Path, lean: str, scratch: Path,
                   env: dict[str, str], timeout: float) -> dict[str, dict]:
    pending = {s.module: s for s in sources}
    if len(pending) != len(sources):
        raise ValueError("Multiple source paths map to the same Lean module")
    results: dict[str, dict] = {}
    while pending:
        ready = [s for s in pending.values() if pending.keys().isdisjoint(s.imports)]
        if not ready:
            results.update({name: {"status": "blocked_import_cycle"} for name in pending})
            break
        for source in ready:
            del pending[source.module]
            unavailable = [name for name in source.imports if name in results
                           and results[name]["status"] != "built"]
            if unavailable:
                results[source.module] = {"status": "blocked_imports", "imports": unavailable}
                continue
            output = (scratch / source.path).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            result = _run([lean, "--root", str(root), "-o", str(output), str(root / source.path)],
                          cwd=scratch, env=env, timeout=timeout)
            digest = hashlib.sha256((root / source.path).read_bytes()).hexdigest()
            if digest != source.sha256:
                results[source.module] = {"status": "source_changed"}
            elif not result.returncode:
                results[source.module] = {"status": "built"}
            else:
                results[source.module] = {
                    "status": "build_failed",
                    "diagnostic": _diagnostic(result, scratch),
                }
    return results


def _run_probe(kind: str, modules: list[str], lean: str, scratch: Path,
               env: dict[str, str], timeout: float) -> dict:
    """Keep the tools in separate import environments: their graph helpers overlap."""
    probe = PROBES[kind]
    wrapper, output = scratch / "AuditRun.lean", scratch / "probe.json"
    output.unlink(missing_ok=True)
    imports = "".join(f"import {module}\n" for module in modules)
    names = ", ".join(chr(96) + module for module in modules)
    command = "#eval" if kind == "graph" else "run_meta"
    # LeanGraph opens the target oleans in an isolated environment. The
    # duplicate linter needs a non-module importer with alias bodies loaded.
    imports = "" if kind == "graph" else imports
    wrapper.write_text(f"import {probe}\n{imports}\nset_option maxHeartbeats 0\n"
                       f"{command} {probe}.writeAudit {json.dumps(str(output), ensure_ascii=False)} "
                       f"#[{names}]\n", encoding="utf-8")
    result = _run([lean, str(wrapper)], cwd=scratch, env=env, timeout=timeout)
    if result.returncode or not output.is_file():
        return {"status": "failed", "diagnostic": _diagnostic(result, scratch)}
    return {"status": "complete", "result": json.loads(output.read_text(encoding="utf-8"))}


def audit(root: Path, out: Path, *, lean: str, lake: str, dependency_path: str | None,
          timeout: float, extra_paths: tuple[str, ...] = (), require_history: bool = False) -> bool:
    sources = discover(root)
    if not sources:
        raise ValueError(f"No Lean sources found in {root}")
    executable = shutil.which(lean)
    if executable is None:
        raise RuntimeError(f"Could not find Lean executable {lean}")
    lean = str(Path(executable).absolute())
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = f"leanprover/lean4:v{TOOLCHAIN}"
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
    env.pop("LEAN_PATH", None)
    version = _run([lean, "--version"], cwd=TOOLS, env=env, timeout=timeout)
    if version.returncode or not re.search(rf"\bversion {re.escape(TOOLCHAIN)},", version.stdout):
        raise RuntimeError(f"Expected Lean {TOOLCHAIN}, got {version.stdout.strip() or version.stderr.strip()}")
    build_probes = dependency_path is not None
    if dependency_path is None:
        build = _run([lake, "build", "AlephAuditProbes"], cwd=TOOLS, env=env, timeout=timeout)
        if build.returncode:
            raise RuntimeError(f"Lake could not build the audit probes:\n{build.stdout}{build.stderr}")
        paths = _run([lake, "env", "printenv", "LEAN_PATH"], cwd=TOOLS, env=env, timeout=timeout)
        if paths.returncode:
            raise RuntimeError(f"Lake could not resolve the audit dependency path:\n{paths.stderr}")
        dependency_path = paths.stdout.strip()

    paths = [*dependency_path.split(os.pathsep), *extra_paths]
    dependency_path = os.pathsep.join(str(Path(p).resolve()) for p in paths if p)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".aleph-audit-", dir=out.parent) as tmp:
        scratch = Path(tmp)
        env["LEAN_PATH"] = str(scratch) + os.pathsep + dependency_path
        if build_probes:
            for probe in PROBES.values():
                result = _run([lean, "--root", str(TOOLS), "-o", str(scratch / f"{probe}.olean"),
                               str(TOOLS / f"{probe}.lean")], cwd=scratch, env=env, timeout=timeout)
                if result.returncode:
                    raise RuntimeError(f"Could not build {probe}:\n{_diagnostic(result, scratch)}")

        builds = _build_sources(sources, root, lean, scratch, env, timeout)
        groups = []
        for name, planned in audit_groups(sources):
            included = [module for module in planned if builds[module]["status"] == "built"]
            group = {
                "name": name,
                "modules": included,
                "excluded": [module for module in planned if module not in included],
            }
            for kind in PROBES:
                group[kind] = (_run_probe(kind, included, lean, scratch, env, timeout)
                               if included else {"status": "no_buildable_modules"})
            groups.append(group)

        report = {
            "schema": SCHEMA,
            "authority_effect": "None",
            "lean_version": version.stdout.strip(),
            "probe_sha256": {probe: hashlib.sha256((TOOLS / f"{probe}.lean").read_bytes()).hexdigest()
                             for probe in PROBES.values()},
            "dependency_mode": "explicit_lean_path" if build_probes else "lake",
            "require_history": require_history,
            "sources": [{
                "path": s.path.as_posix(), "module": s.module, "category": s.category,
                "sha256": s.sha256, "source_imports": list(s.imports), **builds[s.module],
            } for s in sources],
            "groups": groups,
        }
        staged = scratch / "report.json"
        staged.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        staged.replace(out)

    incomplete = any((require_history or s.category != "historical") and builds[s.module]["status"] != "built"
                     for s in sources)
    incomplete |= any((require_history or not g["name"].startswith("historical:")) and
                      any(g[kind]["status"] != "complete" for kind in PROBES) for g in groups)
    print(f"Audited {sum(r['status'] == 'built' for r in builds.values())}/{len(sources)} source files. "
          f"See {out} for scoped results and exclusions.")
    return not incomplete


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=PACKAGE)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--lean-path", help="Use explicitly prepared Lean 4.35 dependency oleans")
    parser.add_argument("--extra-lean-path", action="append", default=[],
                        help="Append a same-version artifact root, for example for the historical pilot")
    parser.add_argument("--require-history", action="store_true",
                        help="Exit unsuccessfully if a historical source or probe is unavailable")
    parser.add_argument("--timeout", type=float, default=300)
    args = parser.parse_args(argv)
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        complete = audit(args.root.resolve(), args.out.resolve(), lean=args.lean, lake=args.lake,
                         dependency_path=args.lean_path, timeout=args.timeout,
                         extra_paths=tuple(args.extra_lean_path), require_history=args.require_history)
    except (OSError, RuntimeError, ValueError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
