"""Audit every Level Engine declaration under the shared Lean 4.35 package.

The build receipt must match the current source bytes. Fresh evidence is written
under v2; --write replaces the canonical report only after a successful census
and axiom-policy check. Lean runs here; the log parsing, the census, the policy
check, the rendered report and its digest are the native engine's
(``omega_lifts::level_engine::checks``). AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
from typing import Any

from omega_engine_pfp.domain.lean_bridge.models import STANDARD_LEAN_AXIOMS

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    ContextRefusal,
    LevelEngineResourcesPort,
    configure_context,
    current_context,
)
from omega_engine_pfp.infrastructure.level_engine.host.native_port import NativeRefusal, check
from omega_engine_pfp.infrastructure.level_engine.host.lean_build import (
    PINNED_TOOLCHAIN,
    run_lean,
    source_hashes,
    sources_match,
    workspace,
    write_receipt,
)
from omega_engine_pfp.infrastructure.level_engine.host.lean_gen import reported

POLICY = frozenset(STANDARD_LEAN_AXIOMS)


def _native(op: str, **payload: object) -> Any:
    """One native decision; an engine refusal keeps its code as a ``ContextRefusal``."""
    try:
        return check(op, **payload)
    except NativeRefusal as error:
        raise ContextRefusal(error.code, error.detail) from error


def collect() -> tuple[int, str, dict[str, str]]:
    root = workspace()
    receipt = current_context().current_path("lean/build_receipt.json")
    try:
        previous = json.loads(receipt.read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError) as exc:
        raise ContextRefusal("LEAN_BUILD_REQUIRED", "run lean build before the axiom audit") from exc
    _native("lean_receipt", previous=previous, toolchain=PINNED_TOOLCHAIN, sources=source_hashes(root))
    source = current_context().lean_path("AxiomReport.lean").relative_to(root).as_posix()
    proc = run_lean(["env", "lean", source], root)
    log = current_context().current_path("lean/axiom_report.log")
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(proc.stdout + proc.stderr, encoding="utf-8")
    if not sources_match(root, previous["sources"]):
        raise ContextRefusal("LEAN_SOURCE_CHANGED", "source bytes changed during the axiom audit")
    return proc.returncode, proc.stdout + proc.stderr, previous["sources"]


def snapshot_sources(report: bytes, audited_sources: dict[str, str]) -> None:
    """Publish hash-bound read resources after a complete successful audit."""
    root = workspace()
    context = current_context()
    copies: dict[str, dict[str, str]] = {}
    pending: dict[str, bytes] = {}
    prefix = "research_programs/level_engine/"
    if not sources_match(root, audited_sources):
        raise ContextRefusal("LEAN_SOURCE_CHANGED", "source changed after the axiom audit")
    for canonical, digest in audited_sources.items():
        if not canonical.endswith(".lean") or canonical == "lakefile.lean":
            continue
        relative = canonical.removeprefix(prefix)
        data = (root / canonical).read_bytes()
        if not _native("file_hashes", root=str(root), paths=[canonical], expected={canonical: digest})["matches"]:
            raise ContextRefusal("LEAN_SOURCE_CHANGED", "source changed while publishing read resources")
        pending[relative] = data
        copies[canonical] = {"snapshot": relative, "sha256": digest}
    if not sources_match(root, audited_sources):
        raise ContextRefusal("LEAN_SOURCE_CHANGED", "source changed while preparing read resources")
    for relative, data in pending.items():
        destination = context.current_path("lean/sources/" + relative)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    report_path = context.current_path("lean/sources/axioms.txt")
    report_path.write_bytes(report)
    copies[prefix + "axioms.txt"] = {"snapshot": "axioms.txt", "sha256": str(_native(
        "file_hashes", root=str(report_path.parent), paths=["axioms.txt"])["hashes"]["axioms.txt"])}
    receipts = dict(_native("file_hashes", root=str(context.current_path("lean")),
                            paths=["build_receipt.json", "axiom_audit_receipt.json"])["hashes"])
    write_receipt("lean/sources/manifest.json", {
        "schema": "level-engine.lean-read-resources.v2", "authority_effect": "None",
        "canonical_root": "lean4", "toolchain": PINNED_TOOLCHAIN, "sources": copies,
        "receipt_sha256": receipts,
        "scope": "Exact read-only source and axiom-report copies from the recorded successful build and audit; no compiled artifacts or new authority.",
    })


def main(argv: list[str] | None = None, *, context: LevelEngineResourcesPort | None = None) -> int:
    if context is not None:
        configure_context(context)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)
    rc, log, audited_sources = collect()
    want = reported()
    audit = _native("lean_audit", log=log, census=list(want), policy=sorted(POLICY), returncode=rc)
    for line in audit["lines"]:
        print(line)
    report = str(audit["report"])
    data = report.encode("ascii")
    if not sources_match(workspace(), audited_sources):
        raise ContextRefusal("LEAN_SOURCE_CHANGED", "source changed after the axiom audit")
    canonical = current_context().lean_path("axioms.txt")
    decision = _native("lean_canonical", ok=audit["ok"], write=args.write, report=report, canonical=str(canonical))
    if decision["write"]:
        canonical.write_bytes(data)
    for line in decision["lines"]:
        print(line)
    ok = decision["ok"] is True
    fresh = current_context().current_path("lean/axioms.txt")
    fresh.parent.mkdir(parents=True, exist_ok=True)
    fresh.write_bytes(data)
    write_receipt("lean/axiom_audit_receipt.json", {
        "schema_version": 2, "authority_effect": "None", "toolchain": PINNED_TOOLCHAIN,
        "sources": audited_sources, "returncode": 0 if ok else 1,
        "elaboration_returncode": rc, "declarations": audit["declarations"], "census": audit["census"],
        "missing": audit["missing"], "extra": audit["extra"], "duplicates": audit["duplicates"],
        "outside_policy": audit["outside_policy"], "policy": audit["policy"],
        "report_sha256": audit["report_sha256"],
    })
    if ok:
        snapshot_sources(data, audited_sources)
    print(f"{audit['declarations']} declarations reported, {audit['census']} in the census; "
          f"policy {', '.join(sorted(POLICY))}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
