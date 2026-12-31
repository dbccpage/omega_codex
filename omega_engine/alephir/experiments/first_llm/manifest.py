"""Stage manifests, content hashes, resource measurement and the stage cache.

AuthorityEffect: None.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import os
import shlex
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

try:  # Unix only; Windows uses the Win32 call below
    import resource
except ImportError:
    resource = None

MANIFEST_SCHEMA = "first-llm.stage-manifest/v1"
HERE = Path(__file__).resolve().parent
# source files whose change must rerun a stage
CODE = {
    "preflight": ["preflight.py"], "extract": ["extract.py", "lean/ModuleImports.lean"],
    "build": ["build.py", "serialize.py"], "validate": ["validate.py"], "tokenize": ["tokenize_stage.py"],
    "train": ["train.py", "model.py"], "export": ["export_infer.py", "model.py"],
    "infer": ["export_infer.py", "model.py"], "baselines": ["evaluate.py"],
    "eval-retrieval": ["evaluate.py"], "eval-lean": ["evaluate.py", "lean/LemmaProbe.lean"],
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_json(obj: Any) -> str:
    return hashlib.sha256(canonical_json(obj).encode()).hexdigest()


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(obj, sort_keys=True, indent=1, ensure_ascii=False) + "\n")
    os.replace(tmp, path)


class GzJsonlWriter:
    """Deterministic gzip JSONL: mtime 0, no file name, sorted keys."""

    def __init__(self, path: Path):
        path.parent.mkdir(parents=True, exist_ok=True)
        self.path = path
        self.tmp = path.with_suffix(path.suffix + ".tmp")
        self._raw = open(self.tmp, "wb")
        self._gz = gzip.GzipFile(filename="", mode="wb", fileobj=self._raw, mtime=0, compresslevel=6)
        self.count = 0

    def write(self, obj: Any) -> None:
        self._gz.write((canonical_json(obj) + "\n").encode())
        self.count += 1

    def close(self) -> None:
        self._gz.close()
        self._raw.close()
        os.replace(self.tmp, self.path)


def read_jsonl(path: Path):
    opener = gzip.open if str(path).endswith(".gz") else open
    with opener(path, "rt", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def _windows_peak_mb() -> float:
    import ctypes
    from ctypes import wintypes

    class PMC(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
            (n, ctypes.c_size_t) for n in (
                "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage",
                "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]

    pmc = PMC()
    pmc.cb = ctypes.sizeof(PMC)
    k32, psapi = ctypes.windll.kernel32, ctypes.windll.psapi
    k32.GetCurrentProcess.restype = wintypes.HANDLE
    psapi.GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(PMC), wintypes.DWORD]
    psapi.GetProcessMemoryInfo(k32.GetCurrentProcess(), ctypes.byref(pmc), pmc.cb)
    return round(pmc.PeakWorkingSetSize / 2**20, 1)


def peak_rss_mb() -> float:
    """Peak memory of this process or its largest child (Windows: this process only)."""
    if resource is None:
        return _windows_peak_mb()
    own = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    try:
        # Linux keeps ru_maxrss across exec, so a fresh worker would report its parent's peak.
        with open("/proc/self/status") as f:
            own = next(int(line.split()[1]) for line in f if line.startswith("VmHWM:"))
    except (OSError, StopIteration):
        pass
    kids = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return round(max(own, kids) / 1024.0, 1)


def cpu_seconds() -> float:
    t = os.times()
    return t.user + t.system + t.children_user + t.children_system


class StageRefused(Exception):
    """A typed refusal: the stage stops without output and says why."""

    def __init__(self, reason: str, detail: str = ""):
        super().__init__(f"{reason}: {detail}" if detail else reason)
        self.reason = reason
        self.detail = detail


@dataclass
class StageResult:
    outputs: dict[str, Path]
    facts: dict[str, Any] = field(default_factory=dict)


def _hash_inputs(inputs: dict[str, Path]) -> dict[str, str]:
    out: dict[str, str] = {}
    for key, p in sorted(inputs.items()):
        p = Path(p)
        if p.is_dir():
            files = sorted(q for q in p.rglob("*") if q.is_file() and not q.name.endswith(".tmp"))
            h = hashlib.sha256()
            for q in files:
                h.update(str(q.relative_to(p)).encode() + b"\0" + sha256_file(q).encode())
            out[key] = "dir:" + h.hexdigest()
        elif p.exists():
            out[key] = sha256_file(p)
        else:
            raise StageRefused("missing-input", f"{key}={p}")
    return out


def run_stage(work: Path, stage: str, config: dict[str, Any], inputs: dict[str, Path],
              fn: Callable[[Path], StageResult], *, force: bool = False) -> dict[str, Any]:
    """Content-addressed stage cache.

    The cache key is SHA-256 over (stage, config, input hashes). Outputs live in
    `work/cache/<stage>/<key16>/`. If that directory holds an ok manifest whose outputs
    still hash the same, the stage is reused, not rerun. A changed input or config gives
    a new key, so everything downstream of a change reruns and nothing else does."""
    in_hashes = _hash_inputs(inputs)
    cfg_hash = sha256_json(config)
    code = {f: sha256_file(HERE / f) for f in CODE.get(stage, [])}
    key = sha256_json({"stage": stage, "config": cfg_hash, "inputs": in_hashes, "code": code})
    outdir = work / "cache" / stage / key[:16]
    mpath = outdir / "manifest.json"
    if mpath.exists() and not force:
        old = json.loads(mpath.read_text())
        if old.get("status") == "ok" and _outputs_intact(old):
            old["reused"] = True
            return old
    outdir.mkdir(parents=True, exist_ok=True)
    t0, c0 = time.time(), cpu_seconds()
    manifest: dict[str, Any] = {
        "schema": MANIFEST_SCHEMA, "stage": stage, "cache_key": key, "config": config,
        "config_sha256": cfg_hash, "inputs": in_hashes, "code": code,
        "input_paths": {k: str(v) for k, v in inputs.items()},
        "command": " ".join(shlex.quote(a) for a in sys.argv),
        "started_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t0)),
    }
    try:
        res = fn(outdir)
        manifest["status"] = "ok"
        manifest["outputs"] = {k: {"path": str(v), "sha256": _hash_inputs({k: v})[k]}
                               for k, v in sorted(res.outputs.items())}
        manifest["facts"] = res.facts
    except StageRefused as e:
        manifest["status"] = f"refused:{e.reason}"
        manifest["detail"] = e.detail
    manifest["wall_seconds"] = round(time.time() - t0, 3)
    manifest["cpu_seconds"] = round(cpu_seconds() - c0, 3)
    manifest["peak_rss_mb"] = peak_rss_mb()
    write_json(mpath, manifest)
    with open(work / "cache" / "history.jsonl", "a") as f:
        f.write(canonical_json({k: manifest.get(k) for k in
                ("stage", "cache_key", "status", "wall_seconds", "cpu_seconds", "peak_rss_mb",
                 "started_at")}) + "\n")
    manifest["reused"] = False
    if manifest["status"] != "ok":
        raise StageRefused(manifest["status"].split(":", 1)[1], manifest.get("detail", ""))
    return manifest


def _outputs_intact(old: dict[str, Any]) -> bool:
    for key, rec in (old.get("outputs") or {}).items():
        p = Path(rec["path"])
        try:
            if _hash_inputs({key: p})[key] != rec["sha256"]:
                return False
        except StageRefused:
            return False
    return True
