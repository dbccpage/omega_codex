"""One validator for `aleph_ir.export_receipt/v2` receipts (infrastructure).

AuthorityEffect: None.

Every consumer that accepts exporter output (corpus_export, expr_dag,
production_archive/production_run, wdp_reasoning, verify_replay) calls
`validate_receipt` instead of checking fields of its own.  Digests are
recomputed here from the files; nothing the receipt says about bytes is
trusted.

Two levels (ALEPHIR_REFACTOR_002 F02):

* **inventory** (default): the requested module's shards.  The `.olean` must
  be the requested file, loaded and hashed; every `.olean.server` /
  `.olean.private` that exists on disk next to it must be listed and hashed
  (a missing entry, `read-failed`, or `loaded-not-hashed` is refused); every
  hashed entry must match the file now.  This is partial provenance: imported
  modules are identified by name, not by digest.
* **authenticated**: only when the receipt claims
  `environment_authenticated: true`, and only then, every loaded module must
  have a located, hashed `.olean` (and its present shards hashed), all
  recomputed here.  A claim that fails this is refused, not downgraded.
"""
from __future__ import annotations

import hashlib
import os
from dataclasses import dataclass, field
from pathlib import Path

from ..domain.export_paths import normalize_path
from ..domain.export_receipt import RECORD_SCHEMA, SCHEMA

SHARD_ROLES = ("olean", "olean.server", "olean.private")


def sha256_file(path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def artifact_set_digest(olean) -> str:
    """SHA-256 over the module's present shards (`role:sha256` lines), so a
    changed `.olean.server`/`.olean.private` changes the artifact identity."""
    lines = []
    for role in SHARD_ROLES:
        path = Path(str(olean) + role[len("olean"):])
        if path.is_file():
            lines.append(f"{role}:{sha256_file(path)}")
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def _same_path(a, b) -> bool:
    if a is None or b is None:
        return False
    if normalize_path(a) == normalize_path(b):
        return True
    try:
        return os.path.realpath(a) == os.path.realpath(b)
    except (OSError, ValueError):
        return False


@dataclass
class ReceiptCheck:
    problems: list = field(default_factory=list)
    authenticated: bool = False  # full loaded-environment digest check passed
    coverage: str | None = None

    @property
    def ok(self) -> bool:
        return not self.problems


def _check_entry(art, problems, cache):
    status = art.get("hash_status")
    path = art.get("path")
    if status != "hashed":
        return
    try:
        actual = cache.get(path) or sha256_file(path)
        cache[path] = actual
    except OSError as exc:
        problems.append(f"{path}: unreadable ({exc})")
        return
    if actual != art.get("sha256"):
        problems.append(f"{path}: sha256 {actual} != recorded {art.get('sha256')}")


def _module_shards(arts, module, olean, problems, cache, label):
    """Inventory rule for one module whose `.olean` is at `olean`."""
    mine = {a.get("role"): a for a in arts if a.get("module") == module}
    base = mine.get("olean")
    if base is None:
        problems.append(f"{label}: no .olean entry for {module}")
        return
    if olean is not None and not _same_path(base.get("path"), olean):
        problems.append(f"{label}: provenance names {base.get('path')}, not {olean}")
    if base.get("loaded") is not True or base.get("hash_status") != "hashed":
        problems.append(f"{label}: .olean of {module} not loaded and hashed "
                        f"({base.get('hash_status')})")
    olean_path = olean or base.get("path")
    for role in SHARD_ROLES:
        art = mine.get(role)
        expected = Path(str(olean_path) + role[len("olean"):]) if olean_path else None
        on_disk = expected is not None and expected.is_file()
        # shard identity: each entry must name its own file next to the
        # module's .olean, not any file holding the recorded bytes
        if art is not None and (expected is None or not _same_path(art.get("path"), expected)):
            problems.append(f"{label}: {role} of {module} recorded at {art.get('path')}, "
                            f"expected {expected}")
            continue
        if art is None:
            if on_disk:
                problems.append(f"{label}: existing {role} of {module} omitted from provenance")
            continue
        status = art.get("hash_status")
        if on_disk and status != "hashed":
            problems.append(f"{label}: existing {role} of {module} not hashed ({status})")
        if art.get("loaded") is True and status != "hashed":
            problems.append(f"{label}: loaded {role} of {module} not hashed ({status})")
        if status == "hashed" and not on_disk:
            problems.append(f"{label}: {role} of {module} hashed but absent now")
        _check_entry(art, problems, cache)


def validate_receipt(receipt, *, module, artifact=None, proof_policy=None,
                     compiler=None, require_authenticated=False,
                     allow_truncated=False) -> ReceiptCheck:
    """Problems with `receipt` for `module` at `artifact` (`.olean` path).

    `proof_policy` ("included"/"omitted") and `compiler` (version prefix) are
    checked when given.  `require_authenticated` refuses partial provenance.
    `allow_truncated` is for a caller that records truncation itself.
    """
    out = ReceiptCheck()
    p = out.problems
    if not isinstance(receipt, dict):
        p.append("missing receipt")
        return out
    if receipt.get("schema") != SCHEMA or receipt.get("record_schema") != RECORD_SCHEMA:
        p.append(f"receipt schema {receipt.get('schema')!r}/{receipt.get('record_schema')!r}")
    if receipt.get("module_identity") != module or receipt.get("module_identity_complete") is not True:
        p.append(f"receipt module {receipt.get('module_identity')!r} != {module!r}")
    if receipt.get("process_outcome") != "emitted":
        p.append(f"process_outcome {receipt.get('process_outcome')!r}")
    truncation = receipt.get("truncation")
    if type(truncation) is not bool or (truncation and not allow_truncated):
        p.append("truncated export")
    emitted = receipt.get("records_emitted")
    if type(emitted) is not int or emitted < 0:
        p.append("records_emitted not a natural number")
    if proof_policy is not None and (
            receipt.get("proof_body_policy") != proof_policy
            or receipt.get("theorem_body_is_extracted_proof") is not (proof_policy == "included")):
        p.append("proof-body policy differs from the request")
    if receipt.get("omitted_theorem_body_is_extracted_proof") is not False:
        p.append("omitted theorem body claimed as extracted proof")
    if compiler is not None and not str(receipt.get("compiler_identity") or "").startswith(compiler):
        p.append(f"compiler {receipt.get('compiler_identity')!r} is not {compiler}")
    cache: dict = {}
    if artifact is not None:
        if not _same_path(receipt.get("requested_artifact"), artifact):
            p.append(f"requested_artifact {receipt.get('requested_artifact')!r} != {artifact}")
        try:
            actual = sha256_file(artifact)
            cache[str(artifact)] = actual
        except OSError as exc:
            p.append(f"{artifact}: unreadable ({exc})")
            actual = None
        if receipt.get("artifact_digest_alg") != "sha256" or receipt.get("artifact_digest") != actual:
            p.append(f"artifact_digest {receipt.get('artifact_digest')!r} != sha256 {actual}")
    prov = receipt.get("provenance")
    if not isinstance(prov, dict) or prov.get("hash_alg") != "sha256":
        p.append("receipt has no sha256 provenance")
        return out
    arts = prov.get("artifacts")
    if not isinstance(arts, list) or not all(isinstance(a, dict) for a in arts):
        p.append("provenance.artifacts malformed")
        return out
    out.coverage = prov.get("coverage")
    _module_shards(arts, module, artifact, p, cache, "inventory")
    claimed = prov.get("environment_authenticated")
    if type(claimed) is not bool:
        p.append("environment_authenticated is not a boolean")
    elif claimed:
        loaded = prov.get("loaded_modules")
        if out.coverage != "all-loaded-declaration-shards" or not isinstance(loaded, list) or not loaded:
            p.append("environment_authenticated without all-loaded coverage")
        else:
            before = len(p)
            for mod in loaded:
                _module_shards(arts, mod, None, p, cache, "authenticated")
            for art in arts:
                if art.get("module") not in loaded and art.get("module") != module:
                    p.append(f"authenticated: unexpected artifact for {art.get('module')}")
            out.authenticated = len(p) == before
    if require_authenticated and not out.authenticated:
        p.append("full environment authentication required, receipt carries partial provenance")
    if p:
        out.authenticated = False
    return out
