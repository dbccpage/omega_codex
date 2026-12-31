"""Stage `extract`: export-ir-v2 shards for the corpus, reusing `aleph-export-ir`.

A module is exported once per (olean SHA-256, exporter SHA-256); an existing shard
whose receipt validates against the same `.olean` is reused. Module imports are read
from `.olean` headers by `lean/ModuleImports.lean`.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Any

from aleph_ir.infrastructure.export_provenance import validate_receipt

from .manifest import StageRefused, StageResult, sha256_file, write_json

HERE = Path(__file__).resolve().parent


def lean_lib(lean: str) -> Path:
    prefix = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
    return Path(prefix) / "lib" / "lean"


def list_modules(lib: Path, roots: list[str]) -> list[str]:
    mods = []
    for root in roots:
        base = lib / root
        for p in base.rglob("*.olean"):
            rel = p.relative_to(lib).with_suffix("")
            mods.append(".".join(rel.parts))
        if (lib / f"{root}.olean").exists():
            mods.append(root)
    return sorted(set(mods))


def read_imports(lean: str, modules: list[str], scratch: Path) -> dict[str, dict[str, Any]]:
    lst = scratch / "modules.txt"
    lst.write_text("\n".join(modules) + "\n")
    out = subprocess.run([lean, "--run", str(HERE / "lean" / "ModuleImports.lean"), str(lst)],
                         capture_output=True, text=True, timeout=3600)
    if out.returncode != 0:
        raise StageRefused("imports-failed", out.stderr[-2000:])
    res = {}
    for line in out.stdout.splitlines():
        j = json.loads(line)
        res[j["module"]] = j
    return res


def closure(targets: list[str], imports: dict[str, list[str]]) -> list[str]:
    seen: set[str] = set()
    stack = list(targets)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(imports.get(m, []))
    return sorted(seen)


def is_target(module: str, prefixes: list[str]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def stage(work: Path, cfg: dict[str, Any]):
    lean, exporter = cfg["lean"], cfg["exporter"]

    def fn(out: Path) -> StageResult:
        lib = lean_lib(lean)
        allmods = list_modules(lib, cfg["roots"])
        targets = [m for m in allmods if is_target(m, cfg["target_prefixes"])]
        if not targets:
            raise StageRefused("no-target-modules", ",".join(cfg["target_prefixes"]))
        info = read_imports(lean, allmods, out)
        imports = {m: sorted(set(v.get("imports", []))) for m, v in info.items()}
        mods = closure(targets, imports)
        shards = Path(cfg.get("shard_store") or (work / "shards"))
        shards.mkdir(parents=True, exist_ok=True)
        exp_hash = sha256_file(Path(exporter))
        exported = reused = imported = failed = 0
        failures = []
        for m in mods:
            olean = Path(info[m]["olean"]) if "olean" in info.get(m, {}) else None
            if olean is None:
                failures.append({"module": m, "why": info.get(m, {}).get("error", "no-olean")})
                failed += 1
                continue
            jl, rc = shards / f"{m}.jsonl", shards / f"{m}.receipt.json"
            tag = shards / f"{m}.key"
            key = f"{sha256_file(olean)} {exp_hash}"
            prior = cfg.get("existing_export")
            if prior and not (tag.exists() and jl.exists()):
                ejl, erc = Path(prior) / f"{m}.jsonl", Path(prior) / f"{m}.receipt"
                if ejl.exists() and erc.exists():
                    try:
                        r0 = json.loads(erc.read_text().strip().splitlines()[-1])
                    except (json.JSONDecodeError, IndexError):
                        r0 = None
                    if r0 is not None and not validate_receipt(r0, module=m, artifact=str(olean)).problems:
                        jl.write_bytes(ejl.read_bytes())
                        write_json(rc, r0)
                        tag.write_text(key)
                        imported += 1
                        continue
            if jl.exists() and rc.exists() and tag.exists() and tag.read_text() == key:
                reused += 1
                continue
            try:
                with open(jl, "wb") as fo:
                    p = subprocess.run([exporter, "--pairs", m, str(olean), "--structured-names"],
                                       stdout=fo, stderr=subprocess.PIPE, timeout=1800)
            except subprocess.TimeoutExpired:
                jl.unlink(missing_ok=True)
                failures.append({"module": m, "why": "export-timeout"})
                failed += 1
                continue
            receipt_text = p.stderr.decode(errors="replace").strip()
            try:
                receipt = json.loads(receipt_text.splitlines()[-1]) if receipt_text else None
            except json.JSONDecodeError:
                receipt = None
            chk = validate_receipt(receipt, module=m, artifact=str(olean)) if p.returncode == 0 else None
            if p.returncode != 0 or chk is None or chk.problems:
                failures.append({"module": m, "why": (chk.problems if chk else receipt_text[-500:])})
                failed += 1
                jl.unlink(missing_ok=True)
                continue
            write_json(rc, receipt)
            tag.write_text(key)
            exported += 1
        index = {"lean_lib": str(lib), "targets": targets, "modules": mods,
                 "imports": {m: imports.get(m, []) for m in mods}, "failures": failures,
                 "shard_dir": str(shards)}
        write_json(out / "corpus.json", index)
        facts = {"modules_in_closure": len(mods), "target_modules": len(targets), "exported": exported,
                 "reused_shards": reused, "imported_from_existing_export": imported, "failed": failed, "exporter_sha256": exp_hash}
        if failed and failed == len(mods):
            raise StageRefused("all-exports-failed", json.dumps(failures[:3]))
        return StageResult({"corpus": out / "corpus.json"}, facts)
    return fn
