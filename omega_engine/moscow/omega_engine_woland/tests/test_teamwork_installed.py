"""Install the small teamwork import closure, not the monorepo distribution.

The real Woland package-data declaration must ship its governed roster. This
offline wheel witness also checks that lightweight orchestration does not fall
back to checkout modules or require the optional native runtime.
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import tomllib

ROOT = Path(__file__).resolve().parents[2]
PROBE = r'''
import importlib.abc
import json
import socket
import sys
import urllib.request
from pathlib import Path

root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root))

class NoOptionalRuntime(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path, target=None):
        if fullname == "omega_engine_woland.runtime" or fullname.startswith("omega_engine_woland.stage.infrastructure"):
            raise ModuleNotFoundError("OPTIONAL_RUNTIME_UNAVAILABLE: " + fullname)

sys.meta_path.insert(0, NoOptionalRuntime())
def forbidden(*args, **kwargs):
    raise AssertionError("NETWORK_FORBIDDEN")
socket.create_connection = forbidden
socket.socket.connect = forbidden
urllib.request.urlopen = forbidden

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
from omega_engine_woland.use_cases.teamwork import HostAcceptanceRequirement, TeamworkRun, next_action, observe
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn

requirement = HostAcceptanceRequirement(source_id="a" * 64,
    checker_id="installed.exact-arithmetic.v1", operation=("host-exact-arithmetic-check",))
run = create_teamwork_run("Check a nontrivial symbolic claim using exact arithmetic", historical_v3=True, run_id="installed-slice",
    acceptance_check=requirement)
assert run.schema_version == "omega.woland.teamwork.v3" and run.acceptance_check == requirement
assert len(run.retinue_coverage["required"]) == 22
run = observe(run, run_hella_check(next_action(run)))
action = next_action(run)
assert action.role_id == "azazello" and action.communication == "pfp"
turn = prepare_teamwork_turn(action)
payload = {**{key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")},
           "answer": {"summary": "Retain the exact calculation binding", "findings": []}}
result = check_teamwork_reply(action, turn, json.dumps(payload).encode(), worker="offline installed fixture")
assert not result.blocked and result.metadata["pfp"]["evidence_grade"] == "UNVERIFIED"
run = observe(run, result)
reloaded = TeamworkRun.model_validate_json(run.model_dump_json())
assert reloaded.retinue_coverage["observed"] == ["hella", "azazello"]
assert next_action(reloaded) == next_action(run)
payload["attempt_id"] = "foreign"
assert check_teamwork_reply(action, turn, json.dumps(payload).encode(), worker="offline fixture").blocked
assert "omega_engine_woland.runtime" not in sys.modules

loaded = {}
for name, module in tuple(sys.modules.items()):
    if not name.startswith("omega_engine") or not getattr(module, "__file__", None):
        continue
    origin = Path(module.__file__).resolve()
    assert origin.is_relative_to(root), (name, str(origin), str(root))
    if origin.suffix == ".py":
        loaded[name] = origin.relative_to(root).as_posix()
print(json.dumps({"status": "PASS", "required_roles": 22,
    "observed_roles": ["hella", "azazello"], "wrong_attempt_refused": True,
    "runtime_imported": False, "network_calls": 0,
    "evidence_verdict": run.evidence_verdict, "modules": loaded}, sort_keys=True))
'''


def execute(arguments, cwd):
    """Keep backend temporary files in the caller's known writable test root."""
    completed = subprocess.run(arguments, cwd=cwd, capture_output=True, text=True,
        timeout=60, env={**os.environ, "TEMP": str(cwd), "TMP": str(cwd), "TMPDIR": str(cwd)})
    assert completed.returncode == 0, completed.stdout + completed.stderr
    return completed.stdout


def test_selected_teamwork_wheel_uses_packaged_roster_and_raw_reply_replay(tmp_path):
    uv = shutil.which("uv")
    assert uv is not None, "Offline wheel probe requires the configured uv installer"
    source = json.loads(execute([sys.executable, "-I", "-c", PROBE, str(ROOT)], tmp_path))
    manifest = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    assert manifest["build-system"]["build-backend"] == "setuptools.build_meta"
    patterns = manifest["tool"]["setuptools"]["package-data"]["omega_engine_woland"]
    assert "the_master_and_margarita/wolands_retinue.yaml" in patterns
    selected = sorted({*source["modules"].values(),
        "omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml"})
    stage, distribution, installed = (tmp_path / name for name in ("stage", "dist", "installed"))
    stage.mkdir()
    bindings = {}
    for name in selected:
        origin = (ROOT / name).resolve()
        assert origin.is_relative_to(ROOT)
        raw = origin.read_bytes()
        target = stage / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        bindings[name] = hashlib.sha256(raw).hexdigest()
    # Restrict discovery to the copied import closure. The roster patterns are
    # the actual production declaration; project metadata describes this probe.
    project = (
        '[build-system]\nrequires=["setuptools>=61.0","wheel"]\n'
        'build-backend="setuptools.build_meta"\n[project]\n'
        'name="woland-retinue-slice-probe"\nversion="0.0.0"\n'
        '[tool.setuptools.packages.find]\nwhere=["."]\n'
        'include=["omega_engine*"]\nnamespaces=true\n'
        '[tool.setuptools.package-data]\n"omega_engine_woland"=' + json.dumps(patterns) + "\n"
    )
    (stage / "pyproject.toml").write_text(project, encoding="utf-8")
    execute([sys.executable, "-m", "build", "--wheel", "--no-isolation",
        "--outdir", str(distribution), str(stage)], tmp_path)
    wheel, = distribution.glob("*.whl")
    execute([uv, "pip", "install", "--offline", "--no-deps", "--no-cache", "--python",
        sys.executable, "--target", str(installed), str(wheel)], tmp_path)
    result = json.loads(execute([sys.executable, "-I", "-c", PROBE, str(installed)], tmp_path))
    assert result == source
    assert all(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest
               for name, digest in bindings.items())
