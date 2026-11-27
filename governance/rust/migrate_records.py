#!/usr/bin/env python3
"""Migrate surviving Rust governance records into one folder per source under governance/rust/records/."""
from __future__ import annotations

import collections
import hashlib
import json
import pathlib
import sys
from typing import Any

DUPLICATE_SIBLINGS = frozenset(
    {
        "code/rust/tests/tfqm_fsp/foliated_fracton_lineon_test.contract.score.yaml",
        "code/rust/tests/tfqm_fsp/fsp_euler_paths.contract.score.yaml",
        "code/rust/tests/tfqm_majorana/majorana_syndrome_readout.contract.score.yaml",
    }
)

SUBJECT_OVERRIDES = {
    "code/rust/tests/cli_review.contract.score.yaml": "code/rust/sciences/physics/quantum_physics/tests/cli_review.rs",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _resolve_doc_subject(repo: pathlib.Path, doc_file: pathlib.Path) -> str | None:
    rel = doc_file.relative_to(repo).as_posix()
    if not rel.endswith(".doc.yaml"):
        return None
    base = rel[: -len(".doc.yaml")]
    for cand in (base, f"{base}.rs", f"{base}.toml"):
        if cand.startswith("code/rust/") and (repo / cand).is_file():
            return cand
    return None


def migrate(repo: pathlib.Path) -> dict[str, Any]:
    rust_root = repo / "code/rust"
    records_root = repo / "governance/rust/records"
    dup_root = repo / "governance/rust/retired/duplicate_siblings"
    absent_root = repo / "governance/rust/retired/absent_subjects"

    moves: list[dict[str, Any]] = []
    counts: collections.Counter[str] = collections.Counter()
    seen_dest: dict[pathlib.Path, str] = {}

    for rec in sorted(rust_root.rglob("*.contract.score.yaml")):
        old_rel = rec.relative_to(repo).as_posix()
        raw = rec.read_bytes()
        digest = sha256_bytes(raw)
        if old_rel in DUPLICATE_SIBLINGS:
            sub_rel = old_rel[len("code/rust/") :]
            dst = dup_root / sub_rel
            disp = "retired_duplicate_sibling"
            subj = ""
        else:
            doc = json.loads(raw)
            art = SUBJECT_OVERRIDES.get(old_rel) or (doc.get("artifact") or "")
            if art.startswith("code/rust/") and (repo / art).is_file():
                sub_rel = art[len("code/rust/") :]
                dst = records_root / sub_rel / "record.contract.score.yaml"
                disp = "migrated_active"
                subj = art
            else:
                sub_rel = old_rel[len("code/rust/") :]
                dst = absent_root / sub_rel
                disp = "retired_absent_subject"
                subj = art
        if dst in seen_dest:
            raise RuntimeError(f"Destination collision {dst}: {seen_dest[dst]} vs {old_rel}")
        seen_dest[dst] = old_rel
        moves.append(
            {
                "kind": "contract_score",
                "old_path": old_rel,
                "new_path": dst.relative_to(repo).as_posix(),
                "subject_path": subj,
                "disposition": disp,
                "sha256": digest,
                "bytes": len(raw),
                "_src": rec,
                "_dst": dst,
                "_raw": raw,
            }
        )
        counts[disp] += 1

    for doc_file in sorted(rust_root.rglob("*.doc.yaml")):
        old_rel = doc_file.relative_to(repo).as_posix()
        raw = doc_file.read_bytes()
        digest = sha256_bytes(raw)
        subj = _resolve_doc_subject(repo, doc_file)
        if subj:
            sub_rel = subj[len("code/rust/") :]
            dst = records_root / sub_rel / "record.doc.yaml"
            disp = "migrated_doc"
        else:
            sub_rel = old_rel[len("code/rust/") :]
            dst = absent_root / sub_rel
            disp = "retired_absent_doc"
        if dst in seen_dest:
            raise RuntimeError(f"Doc destination collision {dst}: {seen_dest[dst]} vs {old_rel}")
        seen_dest[dst] = old_rel
        moves.append(
            {
                "kind": "doc",
                "old_path": old_rel,
                "new_path": dst.relative_to(repo).as_posix(),
                "subject_path": subj or "",
                "disposition": disp,
                "sha256": digest,
                "bytes": len(raw),
                "_src": doc_file,
                "_dst": dst,
                "_raw": raw,
            }
        )
        counts[disp] += 1

    for m in moves:
        m["_dst"].parent.mkdir(parents=True, exist_ok=True)
        m["_dst"].write_bytes(m["_raw"])
        assert sha256_bytes(m["_dst"].read_bytes()) == m["sha256"]
        m["_src"].unlink()

    rem_scores = list(rust_root.rglob("*.contract.score.yaml"))
    rem_docs = list(rust_root.rglob("*.doc.yaml"))
    if rem_scores or rem_docs:
        raise RuntimeError(f"Stray sidecars remaining under code/rust: scores={len(rem_scores)}, docs={len(rem_docs)}")

    empty_dirs = [
        d for d in sorted(records_root.rglob("*")) if d.is_dir() and not any(d.iterdir())
    ]
    if empty_dirs:
        raise RuntimeError(f"Empty directories under governance/rust/records: {empty_dirs[:5]}")

    manifest_entries = [{k: v for k, v in m.items() if not k.startswith("_")} for m in moves]
    manifest = {
        "schema_version": "omega.rust-full-migration.v1",
        "total_moved": len(manifest_entries),
        "counts": dict(sorted(counts.items())),
        "entries": manifest_entries,
    }
    manifest_path = repo / "governance/rust/manifests/full_migration_manifest.json"
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))

    return {
        "total_moved": len(manifest_entries),
        "counts": dict(sorted(counts.items())),
        "remaining_sidecars_in_code_rust": 0,
        "empty_dirs_in_records": 0,
    }


def main() -> int:
    repo = pathlib.Path(__file__).resolve().parents[2]
    res = migrate(repo)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
