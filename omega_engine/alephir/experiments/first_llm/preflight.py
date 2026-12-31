"""Stage `preflight`: measure the machine before anything heavy runs.

AuthorityEffect: None.
"""
from __future__ import annotations

import os
import platform
import shutil
import subprocess
from pathlib import Path
from typing import Any

from .manifest import StageResult, write_json


def _cmd(args: list[str]) -> str | None:
    try:
        out = subprocess.run(args, capture_output=True, text=True, timeout=30)
        return (out.stdout or out.stderr).strip().splitlines()[0] if (out.stdout or out.stderr) else None
    except (OSError, subprocess.TimeoutExpired):
        return None


def _meminfo() -> dict[str, int]:
    out: dict[str, int] = {}
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            k, v = line.split(":", 1)
            out[k] = int(v.split()[0]) // 1024
    except OSError:
        pass
    if not out and platform.system() == "Windows":
        import ctypes

        class MS(ctypes.Structure):
            _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong)] + [
                (n, ctypes.c_ulonglong) for n in ("total", "avail", "tpf", "apf", "tv", "av", "ave")]

        m = MS()
        m.dwLength = ctypes.sizeof(MS)
        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
        out = {"MemTotal": m.total // 2**20, "MemAvailable": m.avail // 2**20}
    return out


def measure(work: Path, lean: str, exporter: str, engine: str) -> dict[str, Any]:
    mem = _meminfo()
    du = shutil.disk_usage(work)
    try:
        import torch  # noqa: PLC0415
        torch_v = torch.__version__
        cuda = bool(torch.cuda.is_available())
        gpu = torch.cuda.get_device_name(0) if cuda else None
        vram = int(torch.cuda.get_device_properties(0).total_memory // 2**20) if cuda else None
    except ImportError:
        torch_v, cuda, gpu, vram = None, False, None, None
    cpu_model = None
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    return {
        "os": platform.platform(), "python": platform.python_version(),
        "cpu_model": cpu_model or platform.processor() or None, "cpu_count": os.cpu_count(),
        "ram_total_mb": mem.get("MemTotal"), "ram_available_mb": mem.get("MemAvailable"),
        "disk_free_mb": du.free // 2**20, "torch": torch_v, "cuda": cuda, "gpu": gpu, "vram_mb": vram,
        "lean": _cmd([lean, "--version"]), "rustc": _cmd(["rustc", "--version"]),
        "exporter_present": Path(exporter).exists(), "engine_present": Path(engine).exists(),
        "runtimes": {"ollama": shutil.which("ollama"), "llama_cpp": shutil.which("llama-cli")},
    }


def stage(work: Path, cfg: dict[str, Any]):
    def fn(out: Path) -> StageResult:
        facts = measure(work, cfg["lean"], cfg["exporter"], cfg["engine"])
        envelope = dict(cfg.get("envelope", {}))
        avail = facts["ram_available_mb"] or 0
        envelope.setdefault("train_max_rss_mb", min(4096, max(512, avail // 3)))
        envelope.setdefault("lean_workers", 1)
        facts["envelope"] = envelope
        write_json(out / "preflight.json", facts)
        return StageResult({"preflight": out / "preflight.json"}, facts)
    return fn
