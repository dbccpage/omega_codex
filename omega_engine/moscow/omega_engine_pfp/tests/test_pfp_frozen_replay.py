"""Historical replay must fail closed on drift, escape and network use."""

import hashlib
import json

import pytest

from omega_engine_pfp.infrastructure.adapters.pfp_frozen_replay import inside, replay_bundle


def bundle_fixture(root, source):
    bundle = root / "evidence"
    name = "replay_probe/__main__.py"
    target = bundle / "frozen_sources" / name
    target.parent.mkdir(parents=True)
    target.write_bytes(source)
    manifest = {
        "schema": "pfp.frozen-runtime-bundle.v1",
        "files": {name: hashlib.sha256(source).hexdigest()},
        "evidence_paths": [],
        "profiles": {"probe": {"module": "replay_probe", "argv": []}},
    }
    (bundle / "frozen_runtime.json").write_text(json.dumps(manifest), encoding="utf-8")
    return bundle, target


def test_snapshot_runtime_blocks_network_before_import(tmp_path):
    source = b"""import json, socket
try:
    socket.create_connection(("example.invalid", 443))
except RuntimeError as exc:
    print(json.dumps({"network": str(exc)}))
"""
    bundle, _ = bundle_fixture(tmp_path, source)
    assert replay_bundle(tmp_path, bundle, "probe") == {
        "network": "OFFLINE_REPLAY_NETWORK_FORBIDDEN"
    }
    assert not list((tmp_path / "scratch/pfp-frozen-replay").iterdir())


def test_snapshot_byte_tamper_refuses_before_execution(tmp_path):
    bundle, target = bundle_fixture(tmp_path, b'print("{}")\n')
    target.write_bytes(target.read_bytes() + b" ")
    with pytest.raises(ValueError, match="FROZEN_SOURCE_DIGEST_MISMATCH"):
        replay_bundle(tmp_path, bundle, "probe")


def test_moved_evidence_is_reconstructed_at_its_original_snapshot_path(tmp_path):
    source = b'''import json
from pathlib import Path
print(json.dumps({"retained": Path("omega_engine_education/pilots/evidence/probe/raw.bin").read_bytes().hex()}))
'''
    bundle, _ = bundle_fixture(tmp_path, source)
    current = tmp_path / "omega_engine_woland/tests/pilots/evidence/probe"
    current.mkdir(parents=True)
    raw = b"original retained provider bytes\x00\xff"
    (current / "raw.bin").write_bytes(raw)
    manifest_path = bundle / "frozen_runtime.json"
    manifest = json.loads(manifest_path.read_bytes())
    manifest["evidence_paths"] = ["omega_engine_education/pilots/evidence/probe"]
    manifest_bytes = json.dumps(manifest).encode()
    manifest_path.write_bytes(manifest_bytes)
    assert replay_bundle(tmp_path, bundle, "probe") == {"retained": raw.hex()}
    assert manifest_path.read_bytes() == manifest_bytes
    assert (current / "raw.bin").read_bytes() == raw
    assert not (tmp_path / "omega_engine_education").exists()
    assert not list((tmp_path / "scratch/pfp-frozen-replay").iterdir())


@pytest.mark.parametrize(
    "name", ["../escape.py", ".git/config", ".GIT/config", "nested/../../escape.py"]
)
def test_snapshot_paths_cannot_escape_or_write_git(tmp_path, name):
    with pytest.raises(ValueError, match="FROZEN_REPLAY_PATH_ESCAPE"):
        inside(tmp_path, name)


def test_snapshot_blocks_udp_before_import(tmp_path):
    source = b"""import json, socket
try:
    socket.socket(socket.AF_INET, socket.SOCK_DGRAM).sendto(b"probe", ("127.0.0.1", 9))
except RuntimeError as exc:
    print(json.dumps({"network": str(exc)}))
"""
    bundle, _ = bundle_fixture(tmp_path, source)
    assert replay_bundle(tmp_path, bundle, "probe") == {
        "network": "OFFLINE_REPLAY_NETWORK_FORBIDDEN"
    }


def test_evidence_cannot_replace_verified_executable(tmp_path):
    bundle, _ = bundle_fixture(tmp_path, b'print("{}")\n')
    evidence = tmp_path / "replay_probe"
    evidence.mkdir()
    (evidence / "__main__.py").write_text('raise RuntimeError("unverified executable")\n')
    path = bundle / "frozen_runtime.json"
    manifest = json.loads(path.read_bytes())
    manifest["evidence_paths"] = ["replay_probe"]
    path.write_text(json.dumps(manifest), encoding="utf-8")
    assert replay_bundle(tmp_path, bundle, "probe") == {}


def test_evidence_cannot_inject_unpinned_package_initializer(tmp_path):
    bundle, _ = bundle_fixture(tmp_path, b'print("{}")\n')
    evidence = tmp_path / "replay_probe"
    evidence.mkdir()
    (evidence / "__init__.py").write_text('raise RuntimeError("unverified initializer")\n')
    path = bundle / "frozen_runtime.json"
    manifest = json.loads(path.read_bytes())
    manifest["evidence_paths"] = ["replay_probe"]
    path.write_text(json.dumps(manifest), encoding="utf-8")
    assert replay_bundle(tmp_path, bundle, "probe") == {}


def test_evidence_cannot_execute_unpinned_helper_module(tmp_path):
    from omega_engine_pfp.infrastructure.adapters.pfp_frozen_replay import FrozenReplayRefusal

    source = b"""import json
from replay_probe.helper import VALUE
print(json.dumps({"value": VALUE}))
"""
    bundle, _ = bundle_fixture(tmp_path, source)
    evidence = tmp_path / "replay_probe"
    evidence.mkdir()
    (evidence / "helper.py").write_text('VALUE = "UNPINNED_HELPER_EXECUTED"\n', encoding="utf-8")
    path = bundle / "frozen_runtime.json"
    manifest = json.loads(path.read_bytes())
    manifest["evidence_paths"] = ["replay_probe"]
    path.write_text(json.dumps(manifest), encoding="utf-8")
    with pytest.raises(FrozenReplayRefusal, match="FROZEN_REPLAY_UNPINNED_IMPORT") as exc_info:
        replay_bundle(tmp_path, bundle, "probe")
    assert exc_info.value.code == "FROZEN_REPLAY_UNPINNED_IMPORT"
    assert not list((tmp_path / "scratch/pfp-frozen-replay").iterdir())


def test_evidence_cannot_execute_unpinned_package_or_syspath_helper(tmp_path):
    from omega_engine_pfp.infrastructure.adapters.pfp_frozen_replay import FrozenReplayRefusal

    pkg_root = tmp_path / "case_pkg"
    pkg_root.mkdir()
    pkg_bundle, _ = bundle_fixture(pkg_root, b"import unpinned_pkg\nprint('{}')\n")
    unpinned_pkg = pkg_root / "unpinned_pkg"
    unpinned_pkg.mkdir()
    (unpinned_pkg / "__init__.py").write_text('VALUE = 1\n', encoding="utf-8")
    pkg_manifest_path = pkg_bundle / "frozen_runtime.json"
    pkg_manifest = json.loads(pkg_manifest_path.read_bytes())
    pkg_manifest["evidence_paths"] = ["unpinned_pkg"]
    pkg_manifest_path.write_text(json.dumps(pkg_manifest), encoding="utf-8")
    with pytest.raises(FrozenReplayRefusal, match="FROZEN_REPLAY_UNPINNED_IMPORT") as exc_info:
        replay_bundle(pkg_root, pkg_bundle, "probe")
    assert exc_info.value.code == "FROZEN_REPLAY_UNPINNED_IMPORT"

    sp_root = tmp_path / "case_syspath"
    sp_root.mkdir()
    sp_source = b"""import sys
sys.path.insert(0, "replay_probe")
import helper
print("{}")
"""
    sp_bundle, _ = bundle_fixture(sp_root, sp_source)
    sp_ev = sp_root / "replay_probe"
    sp_ev.mkdir()
    (sp_ev / "helper.py").write_text('VALUE = 1\n', encoding="utf-8")
    sp_manifest_path = sp_bundle / "frozen_runtime.json"
    sp_manifest = json.loads(sp_manifest_path.read_bytes())
    sp_manifest["evidence_paths"] = ["replay_probe"]
    sp_manifest_path.write_text(json.dumps(sp_manifest), encoding="utf-8")
    with pytest.raises(FrozenReplayRefusal, match="FROZEN_REPLAY_UNPINNED_IMPORT") as exc_info:
        replay_bundle(sp_root, sp_bundle, "probe")
    assert exc_info.value.code == "FROZEN_REPLAY_UNPINNED_IMPORT"

    sub_root = tmp_path / "case_syspath_subpkg"
    sub_root.mkdir()
    sub_source = b'import sys\nsys.path.insert(0, "ev")\nimport subpkg.helper\nprint("{}")\n'
    sub_bundle, _ = bundle_fixture(sub_root, sub_source)
    pinned_sub = sub_bundle / "frozen_sources/ev/subpkg/pinned.py"
    pinned_sub.parent.mkdir(parents=True)
    pinned_sub.write_bytes(b"OK = 1\n")
    (sub_root / "ev/subpkg").mkdir(parents=True)
    (sub_root / "ev/subpkg/helper.py").write_text("VALUE = 1\n", encoding="utf-8")
    sub_manifest_path = sub_bundle / "frozen_runtime.json"
    sub_manifest = json.loads(sub_manifest_path.read_bytes())
    import hashlib
    sub_manifest["files"]["ev/subpkg/pinned.py"] = hashlib.sha256(b"OK = 1\n").hexdigest()
    sub_manifest["evidence_paths"] = ["ev"]
    sub_manifest_path.write_text(json.dumps(sub_manifest), encoding="utf-8")
    with pytest.raises(FrozenReplayRefusal, match="FROZEN_REPLAY_UNPINNED_IMPORT") as exc_info:
        replay_bundle(sub_root, sub_bundle, "probe")
    assert exc_info.value.code == "FROZEN_REPLAY_UNPINNED_IMPORT"
