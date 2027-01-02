"""Run an explicitly retained PFP runtime offline after active code moves.

The bundle pins historical sources; it never installs a legacy import facade in
the active application. All execution occurs in a disposable local directory.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
from importlib import resources
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


_PROMPT_SOURCE_PREFIX = "omega_engine_education/pfp/infrastructure/yaml/prompts/versioned/"
_PROMPT_RESOURCE_PREFIX = "infrastructure/yaml/prompts/versioned/"
# Original identities and original byte digests; not current-render input pins.
_FROZEN_PROMPT_SOURCES = {
    "PFP-prompt-role-registry-v1.0.0.yaml": (
        "PFP-prompt-role-registry-v1.0.0.yaml",
        "34df63f05c168570e7942dc7cd4c4ddd4911723f35996dc008390bdc4e504d68",
    ),
    "PFP-R0001-v1.0.0.yaml": (
        "PFP-R0001-v1.0.0.yaml",
        "b742ae28054e7745ce29820f594b52f217379154778b9b24e79fd70f8ac0babe",
    ),
    "PFP-T0001-v1.0.0.yaml": (
        "PFP-T0001-v1.0.0.yaml",
        "d5da7ada446ade90d33ba3910838bb1f74eaa9a645243c20b39a39d484638195",
    ),
    "PFP-T0002-v1.0.0.yaml": (
        "PFP-T0002-v1.0.0.yaml",
        "783ba0fc4f809a9aa663e181e03912aaf91907fdac3b4d22232788b85201e3e0",
    ),
    "PFP-T0003-v1.0.0.yaml": (
        "PFP-T0003-v1.0.0.yaml",
        "4da19cc6a7430a6d584c95abfa30ac92f756f716f4f73975244a802ea7626ecd",
    ),
    "README.md": (
        "historical/v1.0.0/README.md",
        "9fc9e32004dc0328441da20b6aa52bb2ffa52b4352447f635f65a897c54f7e82",
    ),
}


def read_frozen_prompt_source(original_path: str) -> bytes:
    """Read one explicitly relocated v1.0.0 source by its original identity.

    Reads packaged historical data when present; otherwise uses the pinned Git
    object. Main retired v1.0.0 assets to Git, so an installation without those
    objects returns FROZEN_SOURCE_UNAVAILABLE. It never substitutes current data.
    Executing an old campaign still requires its bound replay bundle.
    No prefix rewrite, current-profile fallback or legacy import is installed.
    """
    if type(original_path) is not str or not original_path.startswith(_PROMPT_SOURCE_PREFIX):
        raise ValueError("UNKNOWN_FROZEN_PROMPT_SOURCE")
    selected = _FROZEN_PROMPT_SOURCES.get(original_path[len(_PROMPT_SOURCE_PREFIX):])
    if selected is None:
        raise ValueError("UNKNOWN_FROZEN_PROMPT_SOURCE")
    relative, expected = selected
    target = resources.files("omega_engine_pfp").joinpath(_PROMPT_RESOURCE_PREFIX + relative)
    try:
        raw = target.read_bytes()
    except FileNotFoundError as exc:
        try:
            raw = subprocess.check_output(
                ["git", "show", f"56e1e552c5:omega_engine_pfp/{_PROMPT_RESOURCE_PREFIX}{relative}"],
                cwd=Path(__file__).resolve().parents[3],
                stderr=subprocess.DEVNULL,
            )
        except Exception:
            raise ValueError("FROZEN_SOURCE_UNAVAILABLE:" + original_path) from exc
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError("FROZEN_SOURCE_DIGEST_MISMATCH:" + original_path)
    return raw


def inside(root: Path, name: str) -> Path:
    relative = Path(name)
    target = (root / relative).resolve()
    if (
        relative.is_absolute()
        or not target.is_relative_to(root.resolve())
        or relative.drive
        or any(part.casefold() == ".git" for part in relative.parts)
    ):
        raise ValueError("FROZEN_REPLAY_PATH_ESCAPE")
    return target


_PY_EXECUTABLE_SUFFIXES = frozenset({".py", ".pyc", ".pyo", ".pyd", ".pyw"})


class FrozenReplayRefusal(ValueError, RuntimeError):
    """Typed refusal for frozen replay integrity or custody violations."""

    def __init__(self, code: str, detail: str = "") -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}:{detail}" if detail else code)


def _module_name_for_relpath(relpath: str) -> str | None:
    if relpath.endswith("/__init__.py"):
        return relpath[: -len("/__init__.py")].replace("/", ".")
    for suffix in _PY_EXECUTABLE_SUFFIXES:
        if relpath.endswith(suffix):
            stem = relpath[: -len(suffix)].split(".", 1)[0]
            return stem.replace("/", ".")
    return None


def replay_bundle(repository: Path, bundle: Path, profile: str) -> object:
    repository, bundle = repository.resolve(), bundle.resolve()
    if not bundle.is_relative_to(repository):
        raise ValueError("BUNDLE_OUTSIDE_REPOSITORY")
    manifest = json.loads((bundle / "frozen_runtime.json").read_bytes())
    if manifest["schema"] != "pfp.frozen-runtime-bundle.v1":
        raise ValueError("UNKNOWN_FROZEN_RUNTIME_SCHEMA")
    selected = manifest["profiles"][profile]
    scratch = repository / "scratch" / "pfp-frozen-replay"
    scratch.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="snapshot-", dir=scratch)).resolve()
    if not stage.is_relative_to(scratch.resolve()):
        raise ValueError("INVALID_REPLAY_TEMP_ROOT")
    try:
        (stage / ".git").mkdir()
        pinned_files = set(manifest["files"].keys())
        excluded_modules: dict[str, str] = {}
        # Copy non-executable records before installing verified executables.
        # Unpinned Python files in evidence trees are excluded and recorded so
        # any attempt to import them fails with FROZEN_REPLAY_UNPINNED_IMPORT.
        for name in manifest["evidence_paths"]:
            source_name = (
                "omega_engine_woland/tests/pilots" + name[len("omega_engine_education/pilots"):]
                if name == "omega_engine_education/pilots" or name.startswith("omega_engine_education/pilots/")
                else name
            )
            src_root = inside(repository, source_name)
            dst_root = inside(stage, name)

            def _ignore_evidence(cur_dir: str, entries: list[str]) -> set[str]:
                ignored: set[str] = set()
                cur_path = Path(cur_dir)
                rel_from_src = cur_path.relative_to(src_root)
                for entry in entries:
                    if entry == "__pycache__":
                        ignored.add(entry)
                        continue
                    item_src = cur_path / entry
                    if item_src.is_file() and item_src.suffix.lower() in _PY_EXECUTABLE_SUFFIXES:
                        rel_stage = (dst_root / rel_from_src / entry).relative_to(stage).as_posix()
                        if rel_stage not in pinned_files:
                            mod_name = _module_name_for_relpath(rel_stage)
                            if mod_name is not None:
                                excluded_modules[mod_name] = rel_stage
                            if "source_snapshot" not in Path(rel_stage).parts:
                                ignored.add(entry)
                return ignored

            shutil.copytree(
                src_root,
                dst_root,
                ignore=_ignore_evidence,
                dirs_exist_ok=True,
            )
        allowed_py: set[str] = set()
        for name, expected in manifest["files"].items():
            raw = inside(bundle / "frozen_sources", name).read_bytes()
            if hashlib.sha256(raw).hexdigest() != expected:
                raise ValueError("FROZEN_SOURCE_DIGEST_MISMATCH:" + name)
            target = inside(stage, name)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            if target.suffix == ".py":
                allowed_py.add(name)
                mod_name = _module_name_for_relpath(name)
                if mod_name is not None:
                    excluded_modules.pop(mod_name, None)
                for parent in target.parents:
                    if parent == stage:
                        break
                    marker = parent / "__init__.py"
                    marker_rel = marker.relative_to(stage).as_posix()
                    allowed_py.add(marker_rel)
                    pkg_mod = _module_name_for_relpath(marker_rel)
                    if pkg_mod is not None:
                        excluded_modules.pop(pkg_mod, None)
                    if marker_rel not in manifest["files"]:
                        marker.write_bytes(b"")
        # Block network access and unpinned local imports before importing the historical application.
        driver = """import importlib, importlib.machinery, json, pathlib, runpy, socket, sys
def deny(*args, **kwargs):
    raise RuntimeError("OFFLINE_REPLAY_NETWORK_FORBIDDEN")
socket.create_connection = deny
socket.socket.connect = deny
socket.socket.connect_ex = deny
socket.socket.sendto = deny
if hasattr(socket.socket, "sendmsg"):
    socket.socket.sendmsg = deny
socket.getaddrinfo = deny
payload = json.loads(sys.argv[1])
profile = payload["profile"]
stage_root = pathlib.Path(payload["stage"]).resolve()
allowed_py = set(payload["allowed_py"])
excluded_modules = payload["excluded_modules"]
class _PinnedImportGuard:
    @classmethod
    def find_spec(cls, fullname, path=None, target=None):
        if fullname in excluded_modules:
            raise ImportError("FROZEN_REPLAY_UNPINNED_IMPORT:" + excluded_modules[fullname])
        for entry in (path or sys.path):
            try:
                root_path = pathlib.Path(entry).resolve()
            except Exception:
                continue
            if root_path.is_relative_to(stage_root) and root_path != stage_root:
                rel_prefix = root_path.relative_to(stage_root).as_posix().replace("/", ".")
                leaf = fullname.rpartition(".")[2] if path is not None else fullname
                for cand_mod in (f"{rel_prefix}.{leaf}", f"{rel_prefix}.{fullname}"):
                    if cand_mod in excluded_modules:
                        raise ImportError("FROZEN_REPLAY_UNPINNED_IMPORT:" + excluded_modules[cand_mod])
        spec = importlib.machinery.PathFinder.find_spec(fullname, path, target)
        if spec is not None:
            origin_str = getattr(spec, "origin", None)
            if origin_str not in (None, "built-in", "frozen"):
                origin = pathlib.Path(origin_str).resolve()
                if origin.is_relative_to(stage_root):
                    rel = origin.relative_to(stage_root).as_posix()
                    if rel not in allowed_py:
                        raise ImportError("FROZEN_REPLAY_UNPINNED_IMPORT:" + rel)
            elif getattr(spec, "submodule_search_locations", None):
                for loc in spec.submodule_search_locations:
                    loc_path = pathlib.Path(loc).resolve()
                    if loc_path.is_relative_to(stage_root):
                        rel_dir = loc_path.relative_to(stage_root).as_posix()
                        if f"{rel_dir}/__init__.py" not in allowed_py:
                            raise ImportError("FROZEN_REPLAY_UNPINNED_IMPORT:" + rel_dir)
        return None
sys.meta_path.insert(0, _PinnedImportGuard)
if "function" in profile:
    result = getattr(importlib.import_module(profile["module"]), profile["function"])()
    print(json.dumps({key: value.decode("utf-8") for key, value in result.items()}))
else:
    sys.argv = [profile["module"], *profile["argv"]]
    runpy.run_module(profile["module"], run_name="__main__")
"""
        driver_payload = {
            "profile": selected,
            "stage": str(stage),
            "allowed_py": sorted(allowed_py),
            "excluded_modules": excluded_modules,
        }
        environment = dict(
            os.environ,
            PYTHONPATH=str(stage),
            PYTHONDONTWRITEBYTECODE="1",
            PYTHONIOENCODING="utf-8",
            OPENBLAS_NUM_THREADS="1",
            OMP_NUM_THREADS="1",
        )
        for key in tuple(environment):
            if key.endswith("API_KEY") or key.endswith("ACCESS_TOKEN"):
                environment.pop(key)
        completed = subprocess.run(
            [sys.executable, "-B", "-c", driver, json.dumps(driver_payload)],
            cwd=stage,
            env=environment,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
            check=False,
        )
        if completed.returncode:
            if "FROZEN_REPLAY_UNPINNED_IMPORT:" in completed.stderr:
                detail = completed.stderr.split("FROZEN_REPLAY_UNPINNED_IMPORT:", 1)[1].splitlines()[0].strip()
                raise FrozenReplayRefusal("FROZEN_REPLAY_UNPINNED_IMPORT", detail)
            raise RuntimeError("FROZEN_REPLAY_FAILED:\n" + completed.stderr)
        return json.loads(completed.stdout)
    finally:
        if stage.is_relative_to(scratch.resolve()) and stage.name.startswith("snapshot-"):
            shutil.rmtree(stage)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--profile", required=True)
    args = parser.parse_args()
    repository = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())
    print(json.dumps(replay_bundle(repository, args.bundle, args.profile)))


if __name__ == "__main__":
    main()
