"""Verifier environment fingerprinting (infrastructure). Layer: infrastructure. Owns Lean invocation for version probes, source/olean file hashing and compute_env_digest. The digest is a partial fingerprint (binding use prohibited); it sets no verdict.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field, replace
from pathlib import Path

from ..domain import schemas as _schemas


from .verify_common import ENV_FINGERPRINT_KIND, ENV_PROVENANCE_BINDING_USE, NAMESPACE, PILOT_TOOLCHAIN_VERSION, TOOLCHAIN_LABEL, _NAME_RE


def _run_lean(env, args, cwd):
    return subprocess.run([env.resolved_lean(), *args], cwd=cwd,
                          env=env.subprocess_env(), stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True,
                          timeout=env.timeout)


def _toolchain_relation_label(version_line):
    match = re.search(r"version\s+(\d+\.\d+\.\d+)", version_line)
    if not match:
        return "toolchain-unknown"
    found = match.group(1)
    if found == PILOT_TOOLCHAIN_VERSION:
        return "toolchain-matched"
    def _parse(v):
        return tuple(int(p) for p in v.split("."))
    return TOOLCHAIN_LABEL if _parse(found) > _parse(PILOT_TOOLCHAIN_VERSION) else "toolchain-older"


def toolchain_string(env):
    proc = _run_lean(env, ["--version"], cwd=None)
    if proc.returncode != 0:
        raise RuntimeError(f"lean --version failed: {proc.stdout[:500]}")
    version = proc.stdout.strip().splitlines()[0]
    return f"{version} [{_toolchain_relation_label(version)}]"


def _sha256_file(path):
    digest = hashlib.sha256()
    size = 0
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
            size += len(chunk)
    return digest.hexdigest(), size


def _file_record(path):
    """{path, sha256, size} for a file, or a recorded miss (never guessed)."""
    if path is None:
        return None
    path = Path(path)
    try:
        sha, size = _sha256_file(path)
    except OSError as exc:
        return {"path": str(path), "sha256": None, "size": None,
                "error": f"{type(exc).__name__}: {exc}"}
    return {"path": str(path), "sha256": sha, "size": size}


def _module_components(module):
    """Split a module name on dots outside «quoted» components.

    ``Aleph.«0.2.1.3.0.FiniteReportWidth»`` is two components; the file is
    ``Aleph/0.2.1.3.0.FiniteReportWidth.olean``.
    """
    parts, current, quoted = [], "", False
    for char in module:
        if char == "«":
            quoted = True
            continue
        if char == "»":
            quoted = False
            continue
        if char == "." and not quoted:
            parts.append(current)
            current = ""
            continue
        current += char
    parts.append(current)
    return parts


def _module_relpath(module, suffix):
    return Path("/".join(_module_components(module)) + suffix)


def _parse_source_imports(source_path):
    """Import declarations from a module source header, or None.

    Reads only the header region (copyright block comments, ``module`` /
    ``prelude`` lines, then ``[public|private] import`` lines) and stops
    at the first other line.  Used solely to discover the transitive
    module closure; the source is hashed into the manifest but its
    correspondence with the resolved ``.olean`` is not verified (a stale
    source could misstate the closure -- recorded as a gap).
    """
    try:
        text = Path(source_path).read_text(errors="replace")
    except OSError:
        return None
    imports, in_comment = [], False
    for line in text.splitlines():
        stripped = line.strip()
        if in_comment:
            if "-/" in stripped:
                in_comment = False
            continue
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_comment = True
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped in ("module", "prelude"):
            continue
        match = re.fullmatch(
            r"(?:public\s+|private\s+)?import\s+(.+)", stripped)
        if match:
            for name in match.group(1).split():
                if _NAME_RE.fullmatch(name):
                    imports.append(name)
            continue
        break
    return imports


def _resolve_under(roots, relpath):
    """First existing file for relpath under roots, with its root."""
    for root in roots:
        candidate = Path(root) / relpath
        if candidate.is_file():
            return candidate, Path(root)
    return None, None


def compute_env_digest(env, toolchain):
    """Partial replay fingerprint + manifest for the checking environment.

    Returns ``(digest, manifest)``.  The digest is a *partial*
    fingerprint (``ENV_FINGERPRINT_KIND``) and is **prohibited** as a
    provenance binding (``ENV_PROVENANCE_BINDING_USE``): completeness
    cannot be guaranteed, and the manifest says exactly where it stops.

    What is bound into the digest:

    * toolchain string and the compiler executable's resolved path,
      real path, size, and SHA-256 of its contents;
    * the preamble hash and check namespace;
    * the working directory (the subprocess cwd for checks; relative
      ``LEAN_PATH`` entries resolve against it -- note the cwd itself is
      *not* a Lean search root unless listed in ``LEAN_PATH``, verified
      against Lean 4.35.0), the process cwd, the effective ``LEAN_PATH``
      value, recorded ``LEAN_*``/loader environment variables, and the
      ordered search roots actually used for resolution (``LEAN_PATH``
      entries, then the compiler library directory derived from the
      executable path);
    * for every direct import, the implicit ``Init`` prelude, and their
      transitive closure as discovered from module sources: resolved
      artifact path, SHA-256 and size of the ``.olean`` and of any
      ``.ilean`` / ``.olean.private`` / ``.olean.server`` companions,
      plus the source path/hash used for closure discovery.

    Known gaps, recorded in ``manifest["completeness"]["gaps"]``:
    shared libraries the executable loads are not hashed; environment
    variables outside the recorded subset are not captured;
    elaboration-time IO (plugins, ``initialize``, file reads by macros
    in imported modules or the preamble) is not captured; the implicit
    ``Init`` prelude artifact is hashed but its own transitive closure
    is not enumerated (import ``Init`` explicitly to enumerate it, at
    the cost of hashing the whole prelude); modules whose source cannot
    be located contribute their artifact but not their transitive
    imports; a located source is not verified to be the source the
    ``.olean`` was built from; if the executable is a shim (e.g. elan)
    the derived library directory may not exist and library modules may
    be unresolved.  Unresolved modules are listed, never guessed.
    """
    lean_bin = env.resolved_lean()
    lean_real = os.path.realpath(lean_bin)
    workdir = Path(env.workdir)
    cwd = (workdir if workdir.is_absolute()
           else Path.cwd() / workdir).resolve()
    lean_path_entries = env.effective_lean_path()
    lean_path_value = os.pathsep.join(lean_path_entries)

    def resolve_entry(entry):
        path = Path(entry)
        return path.resolve() if path.is_absolute() else (cwd / path).resolve()

    search_roots = [{"origin": f"LEAN_PATH[{i}]", "entry": entry,
                     "resolved": str(resolve_entry(entry))}
                    for i, entry in enumerate(lean_path_entries)]
    libdir = Path(lean_real).parent.parent / "lib" / "lean"
    libdir_exists = libdir.is_dir()
    if not libdir_exists:
        try:
            proc = _run_lean(env, ["--print-libdir"], cwd=None)
            if proc.returncode == 0:
                candidate = Path(proc.stdout.strip().splitlines()[0])
                if candidate.is_dir():
                    libdir = candidate
                    libdir_exists = True
        except (OSError, subprocess.SubprocessError, IndexError):
            pass
    if libdir_exists:
        search_roots.append({"origin": "compiler-libdir", "entry": None,
                             "resolved": str(libdir)})
    artifact_roots = [Path(r["resolved"]) for r in search_roots]

    src_entries = [e for e in os.environ.get("LEAN_SRC_PATH", "").split(os.pathsep)
                   if e]
    prefix = libdir.parent.parent if libdir_exists else Path(lean_real).parent.parent
    source_roots = [resolve_entry(e) for e in src_entries]
    for candidate in (prefix / "src" / "lean", prefix / "src" / "lean" / "lake"):
        if candidate.is_dir():
            source_roots.append(candidate)

    direct = list(env.imports)
    # Every generated check file also loads the Init prelude implicitly,
    # unless Init is already a direct import (then it is expanded).
    queue = [(module, True, False) for module in direct]
    if "Init" not in direct:
        queue.append(("Init", False, True))
    artifacts, seen, gaps = [], set(), []
    while queue:
        module, is_direct, is_implicit = queue.pop(0)
        if module in seen:
            continue
        seen.add(module)
        olean, olean_root = _resolve_under(
            artifact_roots, _module_relpath(module, ".olean"))
        record = {
            "module": module,
            "direct": is_direct,
            "implicit_prelude": is_implicit,
            "resolved_path": str(olean) if olean else None,
            "sha256": None,
            "size": None,
            "companions": {},
            "source_path": None,
            "source_sha256": None,
            "transitive_discovery": None,
            "imports_found": [],
        }
        if olean is None:
            record["transitive_discovery"] = "unresolved"
            gaps.append(f"module {module} not resolved under the recorded "
                        "search roots; its artifact and transitive imports "
                        "are not bound")
        else:
            file_rec = _file_record(olean)
            record["sha256"], record["size"] = file_rec["sha256"], file_rec["size"]
            for suffix in (".ilean", ".olean.private", ".olean.server"):
                companion = Path(str(olean)[:-len(".olean")] + suffix)
                if companion.is_file():
                    record["companions"][suffix] = _file_record(companion)
        if is_implicit:
            record["transitive_discovery"] = "not-expanded-implicit-prelude"
        else:
            roots = ([olean_root] if olean_root else []) + source_roots \
                + artifact_roots + [cwd]
            source, _ = _resolve_under(roots, _module_relpath(module, ".lean"))
            if source is None:
                record["transitive_discovery"] = "source-unavailable"
                gaps.append(f"module {module}: no source located, so its "
                            "transitive imports are not enumerated (the "
                            ".olean itself is hashed)")
            else:
                source_rec = _file_record(source)
                record["source_path"] = str(source)
                record["source_sha256"] = source_rec["sha256"]
                found = _parse_source_imports(source)
                if found is None:
                    record["transitive_discovery"] = "source-unreadable"
                else:
                    record["transitive_discovery"] = "source"
                    record["imports_found"] = found
                    for dep in found:
                        if dep not in seen:
                            queue.append((dep, False, False))
        artifacts.append(record)
    artifacts.sort(key=lambda r: r["module"])
    unresolved = [r["module"] for r in artifacts if r["resolved_path"] is None]

    exe_record = _file_record(lean_real)
    if exe_record["sha256"] is None:
        gaps.append("compiler executable contents could not be hashed")
    if not libdir_exists:
        gaps.append(f"compiler library directory {libdir} does not exist "
                    "(shim executable?); library modules may be unresolved")
    gaps.extend([
        "shared libraries loaded by the compiler executable are not hashed",
        "environment variables outside the recorded subset are not captured",
        "elaboration-time IO (plugins, initialize blocks, macro file reads "
        "in imported modules or the preamble) is not captured",
        "the implicit Init prelude artifact is hashed but its transitive "
        "closure is not enumerated unless Init is imported explicitly",
        "a located module source is not verified to be the source its "
        ".olean was built from; it is used only to discover transitive imports",
    ])
    recorded_env = {k: os.environ[k] for k in sorted(os.environ)
                    if k.startswith("LEAN_")
                    or k in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH",
                             "DYLD_FALLBACK_LIBRARY_PATH")}
    manifest = {
        "schema": "aleph_ir.env_fingerprint/v2",
        "fingerprint_kind": ENV_FINGERPRINT_KIND,
        "provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
        "completeness": {"complete": False, "gaps": gaps},
        "toolchain": toolchain,
        "lean_bin": lean_bin,
        "lean_executable": {"path": lean_bin, "realpath": lean_real,
                            "sha256": exe_record["sha256"],
                            "size": exe_record["size"]},
        "cwd": str(cwd),
        "process_cwd": str(Path.cwd()),
        "lean_path": lean_path_entries,
        "lean_path_value": lean_path_value,
        "recorded_env": recorded_env,
        "search_roots": search_roots,
        "source_roots": [str(r) for r in source_roots],
        "imports": direct,
        "import_artifacts": {
            r["module"]: r["sha256"] for r in artifacts if r["direct"]},
        "artifacts": artifacts,
        "unresolved_modules": unresolved,
        "preamble_sha256": hashlib.sha256(env.preamble.encode()).hexdigest(),
        "namespace": NAMESPACE,
    }
    canonical = json.dumps(manifest, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(canonical.encode()).hexdigest(), manifest
