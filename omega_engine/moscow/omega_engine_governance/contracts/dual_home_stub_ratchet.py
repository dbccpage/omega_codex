"""Dual-home STUB path+symbol inventory ratchet (Wave E v4).

AuthorityEffect: None.

Compares path- and symbol-level inventories against the protected merge base:
  measured == proposed (exact freeze on this branch)
  measured.stub_paths ⊆ protected.stub_paths (no new STUBs vs main)
  proposed ⊆ protected (no baseline inflation)
  STUB→PARSE_ERR laundering blocked
  PROTO surface deletion / kind-demotion blocked
  package MISSING blocked
"""

from __future__ import annotations

import argparse
import io
import json
import subprocess
import sys
import tarfile
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from omega_engine_governance.contracts.dual_home_evidence import sha256_json
from omega_engine_governance.contracts.dual_home_stub_inventory import (
    DEFAULT_PACKAGES,
    PACKAGE_DIRECTORIES,
    FileReport,
    PackageReport,
    classify_source,
    playpen_omega_engine_root,
    scan_packages,
)


def baseline_path() -> Path:
    return Path(__file__).resolve().parent / "packets" / "dual_home_stub_baseline.json"


def baseline_relpath_from_repo() -> str:
    return "omega_engine_governance/contracts/packets/dual_home_stub_baseline.json"


def load_baseline(path: Optional[Path] = None) -> Dict[str, Any]:
    p = path or baseline_path()
    if not p.is_file():
        raise FileNotFoundError(f"dual-home stub baseline missing: {p}")
    return json.loads(p.read_text(encoding="utf-8"))


def baseline_digest(baseline: Dict[str, Any]) -> str:
    return sha256_json(baseline)


def _repo_root() -> Path:
    try:
        out = subprocess.run(
            ["git", "rev-parse", "--show-toplevel"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=True,
        )
        return Path(out.stdout.strip())
    except Exception:
        return playpen_omega_engine_root().parents[3]


def load_baseline_from_git_ref(
    ref: str = "origin/main",
    relpath: Optional[str] = None,
) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    rel = relpath or baseline_relpath_from_repo()
    try:
        out = subprocess.run(
            ["git", "show", f"{ref}:{rel}"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=str(_repo_root()),
            check=False,
        )
    except Exception as exc:
        return None, f"git show failed: {exc}"
    if out.returncode != 0 or not out.stdout.strip():
        return None, f"anchor baseline unavailable at {ref}:{rel}"
    try:
        return json.loads(out.stdout), None
    except json.JSONDecodeError as exc:
        return None, f"anchor baseline JSON invalid: {exc}"


def _paths_from_pkg(pkg: Dict[str, Any], key: str = "stub_paths") -> Set[str]:
    paths = pkg.get(key)
    if isinstance(paths, list):
        return set(str(p).replace("\\", "/") for p in paths)
    return set()


def _proto_symbols_from_pkg(pkg: Dict[str, Any]) -> Dict[str, List[str]]:
    raw = pkg.get("proto_symbols") or {}
    if not isinstance(raw, dict):
        return {}
    out: Dict[str, List[str]] = {}
    for path, syms in raw.items():
        p = str(path).replace("\\", "/")
        if isinstance(syms, list):
            out[p] = sorted(str(s) for s in syms)
    return out


def _file_kinds_from_pkg(pkg: Dict[str, Any]) -> Dict[str, str]:
    raw = pkg.get("file_kinds") or {}
    if not isinstance(raw, dict):
        return {}
    return {str(k).replace("\\", "/"): str(v) for k, v in raw.items()}


def _inventory_from_reports(
    reports: Sequence[PackageReport],
) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    for r in reports:
        if r.counts.get("MISSING"):
            out[r.package] = {
                "missing": True,
                "stub_paths": set(),
                "parse_err_paths": set(),
                "proto_symbols": {},
                "file_kinds": {},
                "counts": dict(r.counts),
            }
            continue
        stubs = {
            d.rel_path.replace("\\", "/")
            for d in r.files_detail
            if d.kind == "STUB"
        }
        parse_errs = {
            d.rel_path.replace("\\", "/")
            for d in r.files_detail
            if d.kind == "PARSE_ERR"
        }
        proto_symbols: Dict[str, List[str]] = {}
        file_kinds: Dict[str, str] = {}
        for d in r.files_detail:
            rel = d.rel_path.replace("\\", "/")
            file_kinds[rel] = d.kind
            if d.kind in ("PROTO", "MIXED") and d.top_level_real:
                proto_symbols[rel] = list(d.top_level_real)
        out[r.package] = {
            "missing": False,
            "stub_paths": stubs,
            "parse_err_paths": parse_errs,
            "proto_symbols": proto_symbols,
            "file_kinds": file_kinds,
            "counts": dict(r.counts),
            "files": r.files,
        }
    return out


def measured_inventory(
    packages: Sequence[str] = DEFAULT_PACKAGES,
) -> Dict[str, Dict[str, Any]]:
    return _inventory_from_reports(scan_packages(packages))


def measured_inventory_from_git_ref(
    ref: str,
    packages: Sequence[str] = DEFAULT_PACKAGES,
    *,
    repo_root: Optional[Path] = None,
) -> Tuple[Optional[Dict[str, Dict[str, Any]]], Optional[str]]:
    """Scan protected Python bytes directly from one Git ref.

    A committed baseline can itself be stale after a repository relocation.
    The protected comparison therefore comes from ``git archive`` at the exact
    ref, not from caller-controlled working-tree files or an obsolete path list.
    """

    root = repo_root or _repo_root()
    proc = subprocess.run(
        ["git", "archive", "--format=tar", ref, "omega_engine/crates"],
        cwd=str(root),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", errors="replace").strip()
        return None, f"protected inventory unavailable at {ref}: {detail}"

    sources: Dict[str, str] = {}
    with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:") as archive:
        for member in archive.getmembers():
            if not member.isfile() or not member.name.endswith(".py"):
                continue
            if member.name.endswith("/__init__.py") or "/__pycache__/" in member.name:
                continue
            extracted = archive.extractfile(member)
            if extracted is None:
                continue
            sources[member.name] = extracted.read().decode("utf-8", errors="replace")

    reports: List[PackageReport] = []
    for logical_name in packages:
        directory_name = PACKAGE_DIRECTORIES.get(logical_name, logical_name)
        prefix = f"omega_engine/crates/{directory_name}/"
        details: List[FileReport] = []
        for path, source in sorted(sources.items()):
            if not path.startswith(prefix):
                continue
            kind, top_real, has_ni, has_rust = classify_source(source)
            logical_path = f"{logical_name}/{path[len(prefix):]}"
            details.append(
                FileReport(
                    rel_path=logical_path,
                    kind=kind,
                    has_not_implemented=has_ni,
                    has_rust_mirror=has_rust,
                    top_level_real=top_real[:32],
                )
            )
        counts = dict(Counter(detail.kind for detail in details))
        if not details:
            counts = {"MISSING": 1}
        reports.append(
            PackageReport(
                package=logical_name,
                files=len(details),
                counts=counts,
                files_detail=details,
            )
        )
    return _inventory_from_reports(reports), None


def baseline_from_inventory(
    template: Dict[str, Any],
    inventory: Dict[str, Dict[str, Any]],
    *,
    version: int = 7,
) -> Dict[str, Any]:
    """Build a deterministic proposed baseline from a measured inventory."""

    baseline = {key: value for key, value in template.items() if key != "packages"}
    baseline["version"] = version
    baseline["inventory_schema_version"] = 2
    baseline["packages"] = {}
    for name in sorted(inventory):
        measured = inventory[name]
        counts = measured["counts"]
        row: Dict[str, Any] = {
            "files": int(measured.get("files", 0)),
            "PROTO": int(counts.get("PROTO", 0)),
            "MIXED": int(counts.get("MIXED", 0)),
            "STUB": int(counts.get("STUB", 0)),
            "EMPTY": int(counts.get("EMPTY", 0)),
            "PARSE_ERR": int(counts.get("PARSE_ERR", 0)),
            "stub_paths": sorted(measured["stub_paths"]),
            "parse_err_paths": sorted(measured["parse_err_paths"]),
            "proto_symbols": {
                path: list(symbols)
                for path, symbols in sorted(measured["proto_symbols"].items())
            },
            "file_kinds": dict(sorted(measured["file_kinds"].items())),
        }
        baseline["packages"][name] = row
    return baseline


def _flat_symbols(proto: Dict[str, List[str]]) -> Set[str]:
    out: Set[str] = set()
    for path, syms in proto.items():
        for s in syms:
            out.add(f"{path}::{s}")
    return out


def evaluate_ratchet(
    baseline: Dict[str, Any],
    packages: Sequence[str] = DEFAULT_PACKAGES,
    *,
    anchor: Optional[Dict[str, Any]] = None,
    allow_bootstrap: bool = False,
) -> Tuple[bool, List[str], Dict[str, Any]]:
    measured = measured_inventory(packages)
    base_pkgs = baseline.get("packages", {})
    anchor_pkgs = (anchor or {}).get("packages", {}) if anchor else {}
    has_anchor = bool(anchor and anchor_pkgs)
    violations: List[str] = []
    report: Dict[str, Any] = {
        "has_anchor": has_anchor,
        "allow_bootstrap": allow_bootstrap,
        "baseline_version": baseline.get("version"),
        "baseline_digest": baseline_digest(baseline),
        "packages": {},
    }

    if not has_anchor and not allow_bootstrap:
        violations.append(
            "anchor baseline unavailable: refuse bootstrap "
            "(pass --allow-bootstrap only for first landing)"
        )
        return False, violations, report

    for name in packages:
        m = measured.get(name)
        if m is None or m.get("missing"):
            violations.append(f"{name}: package MISSING (not progress)")
            continue
        if name not in base_pkgs:
            violations.append(f"{name}: missing from proposed baseline")
            continue

        stubs_now: Set[str] = set(m["stub_paths"])
        parse_errs: Set[str] = set(m["parse_err_paths"])
        proto_now: Dict[str, List[str]] = dict(m["proto_symbols"])
        kinds_now: Dict[str, str] = dict(m["file_kinds"])
        proposed = _paths_from_pkg(base_pkgs[name], "stub_paths")
        proposed_parse = _paths_from_pkg(base_pkgs[name], "parse_err_paths")
        proposed_proto = _proto_symbols_from_pkg(base_pkgs[name])
        proposed_kinds = _file_kinds_from_pkg(base_pkgs[name])

        # Path-level: measured stubs == proposed (no equal-count substitution)
        not_in_proposed = sorted(stubs_now - proposed)
        if not_in_proposed:
            violations.append(
                f"{name}: measured STUB paths not in proposed baseline: {not_in_proposed}"
            )
        only_proposed = sorted(proposed - stubs_now)
        if only_proposed:
            violations.append(
                f"{name}: proposed baseline lists STUBs not measured: {only_proposed}"
            )

        # Symbol-level: measured proto_symbols == proposed
        flat_now = _flat_symbols(proto_now)
        flat_prop = _flat_symbols(proposed_proto)
        if flat_now != flat_prop:
            missing_sym = sorted(flat_prop - flat_now)
            extra_sym = sorted(flat_now - flat_prop)
            if missing_sym:
                violations.append(
                    f"{name}: measured PROTO symbols missing vs proposed: {missing_sym[:20]}"
                )
            if extra_sym:
                violations.append(
                    f"{name}: measured PROTO symbols not in proposed: {extra_sym[:20]}"
                )

        # file_kinds freeze when proposed carries them
        if proposed_kinds:
            for path, kind in proposed_kinds.items():
                now_kind = kinds_now.get(path)
                if now_kind is None:
                    violations.append(
                        f"{name}: required surface deleted (was {kind}): {path}"
                    )
                elif now_kind != kind:
                    # Allow STUB->PROTO/MIXED progress only if proposed also updated
                    # Here measured must match proposed exactly.
                    violations.append(
                        f"{name}: file kind drift {path}: measured={now_kind} proposed={kind}"
                    )

        if has_anchor:
            if name not in anchor_pkgs:
                violations.append(f"{name}: not present in protected main baseline")
                continue
            protected = _paths_from_pkg(anchor_pkgs[name], "stub_paths")
            protected_parse = _paths_from_pkg(anchor_pkgs[name], "parse_err_paths")
            protected_proto = _proto_symbols_from_pkg(anchor_pkgs[name])
            protected_kinds = _file_kinds_from_pkg(anchor_pkgs[name])

            new_vs_main = sorted(stubs_now - protected)
            inflate = sorted(proposed - protected)
            if new_vs_main:
                violations.append(
                    f"{name}: NEW STUB paths vs origin/main: {new_vs_main}"
                )
            if inflate:
                violations.append(
                    f"{name}: proposed baseline inflates vs origin/main: {inflate}"
                )

            # STUB laundered into PARSE_ERR
            laundered = sorted(parse_errs & protected)
            if laundered:
                # only those that were STUB on main, not already PARSE_ERR
                was_stub = sorted(set(laundered) - protected_parse)
                if was_stub:
                    violations.append(
                        f"{name}: STUB laundered into PARSE_ERR (not progress): {was_stub}"
                    )

            # PROTO surface deletion / demotion to STUB vs protected main
            for path, syms in protected_proto.items():
                now_kind = kinds_now.get(path)
                if now_kind is None:
                    violations.append(
                        f"{name}: protected PROTO surface deleted: {path}"
                    )
                    continue
                if now_kind == "STUB":
                    violations.append(
                        f"{name}: protected PROTO surface demoted to STUB: {path}"
                    )
                elif now_kind == "PARSE_ERR":
                    violations.append(
                        f"{name}: protected PROTO surface became PARSE_ERR: {path}"
                    )
                else:
                    # symbol loss on still-PROTO path
                    now_syms = set(proto_now.get(path, []))
                    lost = sorted(set(syms) - now_syms)
                    if lost:
                        violations.append(
                            f"{name}: protected PROTO symbols removed from {path}: {lost}"
                        )

            # Relocation: path present on main inventory but missing entirely
            # and not accounted as intentional stub reduction with kind change
            if protected_kinds:
                for path, kind in protected_kinds.items():
                    if path not in kinds_now and kind in ("PROTO", "MIXED"):
                        violations.append(
                            f"{name}: protected {kind} surface relocated/deleted: {path}"
                        )

            report["packages"][name] = {
                "measured_stubs": len(stubs_now),
                "proposed_stubs": len(proposed),
                "protected_stubs": len(protected),
                "measured_proto_symbols": len(flat_now),
                "parse_err": len(parse_errs),
                "PROTO": int(m["counts"].get("PROTO", 0)),
                "STUB": int(m["counts"].get("STUB", 0)),
            }
        else:
            if parse_errs - proposed_parse:
                unknown_pe = sorted(parse_errs - proposed_parse)
                if unknown_pe:
                    violations.append(
                        f"{name}: unlisted PARSE_ERR paths (add to baseline.parse_err_paths "
                        f"or fix syntax): {unknown_pe}"
                    )
            report["packages"][name] = {
                "measured_stubs": len(stubs_now),
                "proposed_stubs": len(proposed),
                "measured_proto_symbols": len(flat_now),
                "bootstrap_mode": True,
                "parse_err": len(parse_errs),
                "PROTO": int(m["counts"].get("PROTO", 0)),
                "STUB": int(m["counts"].get("STUB", 0)),
            }

    return len(violations) == 0, violations, report


def evaluate_ratchet_default(
    packages: Sequence[str] = DEFAULT_PACKAGES,
    *,
    baseline_file: Optional[Path] = None,
    anchor_ref: str = "origin/main",
    allow_bootstrap: bool = False,
) -> Tuple[bool, List[str], Dict[str, Any]]:
    try:
        baseline = load_baseline(baseline_file)
    except FileNotFoundError as exc:
        return False, [str(exc)], {"has_anchor": False}
    anchor_inventory, anchor_err = measured_inventory_from_git_ref(
        anchor_ref, packages
    )
    if anchor_inventory is None:
        if allow_bootstrap:
            return evaluate_ratchet(
                baseline, packages, anchor=None, allow_bootstrap=True
            )
        return (
            False,
            [anchor_err or "anchor unavailable"],
            {"has_anchor": False, "allow_bootstrap": False},
        )
    anchor = baseline_from_inventory(baseline, anchor_inventory)
    return evaluate_ratchet(baseline, packages, anchor=anchor, allow_bootstrap=False)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Dual-home STUB path+symbol ratchet (Wave E v4)"
    )
    parser.add_argument("--baseline", type=Path, default=None)
    parser.add_argument("--anchor-ref", default="origin/main")
    parser.add_argument(
        "--allow-bootstrap",
        action="store_true",
        help="Allow first-landing bootstrap when origin/main has no baseline",
    )
    parser.add_argument("--packages", default=",".join(DEFAULT_PACKAGES))
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(list(argv) if argv is not None else None)
    packages = [p.strip() for p in args.packages.split(",") if p.strip()]
    ok, violations, measured = evaluate_ratchet_default(
        packages,
        baseline_file=args.baseline,
        anchor_ref=args.anchor_ref,
        allow_bootstrap=args.allow_bootstrap,
    )
    payload = {
        "authority_effect": "None",
        "ok": ok,
        "violations": violations,
        "measured": measured,
    }
    if args.json:
        json.dump(payload, sys.stdout, indent=2)
        sys.stdout.write("\n")
    else:
        print(f"dual_home_stub_ratchet: {'PASS' if ok else 'FAIL'}")
        for v in violations:
            print(f"  - {v}")
        for name, m in measured.get("packages", {}).items():
            print(
                f"  {name}: stubs={m.get('measured_stubs')} "
                f"proto_syms={m.get('measured_proto_symbols')} "
                f"PROTO={m.get('PROTO')}"
            )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())



