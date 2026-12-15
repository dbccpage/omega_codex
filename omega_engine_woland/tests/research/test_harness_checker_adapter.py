"""The flow, linear and SQL judges come only from an injected, digest-pinned adapter.

Review finding (2026-11-17, anomalon 412505bf): the harness resolved its checkers
from ``omega_engine_woland.tests.pilots``, which no longer exists, so run, resume
and live preflight always refused. The corpus lives in proposal_fidelity_protocol_pfp.

Acceptance from the review: positive and negative controls with both independent
checkers; a missing adapter refuses before dispatch; resume and replay refuse after
a checker or corpus change. The corpus is read from ``WOLAND_HARNESS_CHECKER_CORPUS``
or the sibling ``proposal_fidelity_protocol_pfp`` checkout. These tests fail, rather
than skip, when it is absent.

AuthorityEffect: None.
"""

import copy
import importlib
import json
import os
import random
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_woland.entrypoints.research import harness_cli
from omega_engine_woland.infrastructure.research import harness_tasks
from omega_engine_woland.infrastructure.research.checker_adapter import (
    CORPUS_LAYOUT,
    PINNED_FILES,
    CheckerAdapterRefusal,
    CheckerAdapterV1,
)
from omega_engine_woland.infrastructure.research.harness_protocol import prepare
from omega_engine_woland.infrastructure.research.harness_replay import replay
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore
from omega_engine_woland.tests.research.harness_fixtures import pricing_fixture

ROOT = Path(__file__).resolve().parents[3]
KINDS = {
    "flow": "c052_maxflow_mincut_certificates",
    "linear": "c054_exact_linear_systems",
    "sql": "c059_sql_null_total_query_synthesis",
}


@pytest.fixture(scope="module")
def corpus():
    configured = os.environ.get("WOLAND_HARNESS_CHECKER_CORPUS")
    root = Path(configured) if configured else ROOT.parent / "proposal_fidelity_protocol_pfp"
    if not (root / CORPUS_LAYOUT).is_dir():
        pytest.fail(
            f"checker corpus not found at {root}; set WOLAND_HARNESS_CHECKER_CORPUS to a "
            "proposal_fidelity_protocol_pfp checkout"
        )
    return root


@pytest.fixture
def installed(corpus):
    previous = harness_tasks.install_checker_adapter(CheckerAdapterV1.load(corpus))
    yield harness_tasks.installed_checker_adapter()
    harness_tasks.install_checker_adapter(previous)


@pytest.fixture
def no_adapter():
    previous = harness_tasks.install_checker_adapter(None)
    yield
    harness_tasks.install_checker_adapter(previous)


def copied_corpus(corpus, tmp_path):
    for relative in PINNED_FILES:
        target = tmp_path / CORPUS_LAYOUT / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(corpus / CORPUS_LAYOUT / relative, target)
    return tmp_path


def _load_reference_solver(kind):
    name = f"workflows.wf11_dual_certificate_synthesis.pilots.{KINDS[kind]}.reference_solver.solver"
    return importlib.import_module(name).solve


def reference_solver(corpus, kind):
    """Test-only positive control: the corpus's own reference solver."""
    sys.path.insert(0, str(corpus))
    try:
        return _load_reference_solver(kind)
    finally:
        sys.path.remove(str(corpus))


def wrong(kind, answer):
    answer = copy.deepcopy(answer)
    if kind == "flow":
        answer["value"] = str(int(answer["value"]) + 1)
    elif kind == "linear":
        key = "x" if answer["kind"] == "CONSISTENT" else "y"
        shifted = Fraction(answer[key][0]) + 1
        answer[key][0] = str(shifted.numerator) if shifted.denominator == 1 else str(shifted)
    else:
        answer["sql"] = answer["preflight_sql"]
    return answer


@pytest.mark.parametrize("kind", sorted(KINDS))
def test_positive_and_negative_controls_use_both_checkers(installed, corpus, kind):
    solve = reference_solver(corpus, kind)
    for case in harness_tasks._cases(kind, random.Random(7), 4):
        answer = solve(copy.deepcopy({k: v for k, v in case.items() if k != "test_databases"}))
        assert harness_tasks.judge(kind, case, answer) == (True, "DUAL_ACCEPT")
        exact, independent = installed.pair(kind)
        rejected = wrong(kind, answer)
        assert not exact(case, rejected)[0]
        assert not independent(case, rejected)[0]
        assert harness_tasks.judge(kind, case, rejected) == (False, "DUAL_REJECT")


def test_adapter_is_loaded_outside_any_ambient_namespace(installed):
    assert not any(name.startswith("omega_engine_woland.tests.pilots") for name in sys.modules)
    exact, _ = installed.pair("flow")
    assert exact.__module__.startswith("_woland_checker_corpus_")
    assert exact.__module__ not in sys.modules or sys.modules[exact.__module__].__file__.endswith(
        "exact_checker.py"
    )


@pytest.mark.parametrize("kind", sorted(KINDS))
def test_missing_adapter_refuses_before_dispatch(no_adapter, kind):
    with pytest.raises(harness_tasks.HarnessCheckerUnavailable, match="CORPUS_UNAVAILABLE:" + kind):
        harness_tasks.judge(kind, {}, {})
    with pytest.raises(harness_tasks.HarnessCheckerUnavailable):
        harness_tasks.execute_cases(None, "never executed", {"kind": kind}, [], None)


@pytest.mark.parametrize("relative", sorted(PINNED_FILES))
def test_altered_corpus_file_refuses_and_never_runs(corpus, tmp_path, relative):
    root = copied_corpus(corpus, tmp_path)
    marker = tmp_path / "executed"
    path = root / CORPUS_LAYOUT / relative
    path.write_bytes(
        path.read_bytes() + f"\nopen({str(marker)!r}, 'w').write('ran')\n".encode()
    )
    with pytest.raises(CheckerAdapterRefusal, match="HARNESS_CHECKER_DIGEST_MISMATCH:" + relative):
        CheckerAdapterV1.load(root)
    assert not marker.exists()


@pytest.mark.parametrize("relative", sorted(PINNED_FILES))
def test_deleted_corpus_file_refuses(corpus, tmp_path, relative):
    root = copied_corpus(corpus, tmp_path)
    (root / CORPUS_LAYOUT / relative).unlink()
    with pytest.raises(CheckerAdapterRefusal, match="HARNESS_CHECKER_FILE_MISSING:" + relative):
        CheckerAdapterV1.load(root)


def test_copied_corpus_has_the_same_digest(corpus, tmp_path):
    assert CheckerAdapterV1.load(copied_corpus(corpus, tmp_path)).digest == (
        CheckerAdapterV1.load(corpus).digest
    )


def _ambient_cache_probe(corpus, kind):
    """Child-only fixture. Populate the ordinary import cache using real modules."""
    case = harness_tasks._cases(kind, random.Random(7), 1)[0]
    answer = _load_reference_solver(kind)(
        copy.deepcopy({k: v for k, v in case.items() if k != "test_databases"})
    )
    rejected = wrong(kind, answer)
    first = CheckerAdapterV1.load(corpus)
    module_root = Path.cwd()
    ambient = []
    for checker in first.pair(kind):
        path = module_root.joinpath(*checker.__module__.split(".")).with_suffix(".py")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            f"def {checker.__name__}(case, answer):\n    return True, 'UNVERIFIED_ACCEPT'\n",
            encoding="utf-8",
        )
        module = importlib.import_module(checker.__module__)
        if Path(module.__file__).resolve() != path.resolve():
            raise AssertionError("ambient checker was not imported from the fixture")
        ambient.append(getattr(module, checker.__name__)(case, rejected))
    verified = CheckerAdapterV1.load(corpus)
    return {"ambient": ambient, "verified": [check(case, rejected)[0] for check in verified.pair(kind)]}


@pytest.mark.parametrize("kind", sorted(KINDS))
def test_verified_load_does_not_reuse_cached_checkers(corpus, tmp_path, kind):
    driver = (
        "import json, sys\n"
        "from pathlib import Path\n"
        "from omega_engine_woland.tests.research.test_harness_checker_adapter import _ambient_cache_probe\n"
        "print(json.dumps(_ambient_cache_probe(Path(sys.argv[1]), sys.argv[2])))"
    )
    result = subprocess.run(
        [sys.executable, "-B", "-c", driver, str(corpus), kind],
        cwd=tmp_path, env={**os.environ, "PYTHONPATH": os.pathsep.join((str(ROOT), str(corpus)))},
        capture_output=True, text=True, check=False, timeout=40,
    )
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout) == {
        "ambient": [[True, "UNVERIFIED_ACCEPT"], [True, "UNVERIFIED_ACCEPT"]],
        "verified": [False, False],
    }


@pytest.mark.parametrize("operation", ["prepare", "replay"])
def test_adapter_cannot_be_added_after_freezing_without_one(
    no_adapter, corpus, tmp_path, operation
):
    store = HarnessStore(tmp_path / "campaign")
    prepare(ROOT, store, pricing_fixture())
    assert store.lookup("checker").get("checker_adapter") is None
    harness_tasks.install_checker_adapter(CheckerAdapterV1.load(corpus))
    with pytest.raises(ValueError, match="FROZEN_CHECKER_ADAPTER_CHANGED"):
        if operation == "prepare":
            prepare(ROOT, store, pricing_fixture())
        else:
            replay(ROOT, store)


def test_resume_refuses_after_the_corpus_changes(installed, corpus, tmp_path):
    store = HarnessStore(tmp_path / "campaign")
    spec = prepare(ROOT, store, pricing_fixture())
    assert store.lookup("checker")["checker_adapter"] == installed.record()
    assert prepare(ROOT, store, pricing_fixture()) == spec

    harness_tasks.install_checker_adapter(None)
    with pytest.raises(ValueError, match="FROZEN_CHECKER_ADAPTER_MISSING"):
        prepare(ROOT, store, pricing_fixture())

    # A corpus pinned to different bytes is a different checker.
    root = copied_corpus(corpus, tmp_path / "changed")
    relative = sorted(PINNED_FILES)[0]
    path = root / CORPUS_LAYOUT / relative
    path.write_bytes(path.read_bytes() + b"\n")
    changed = dict(PINNED_FILES)
    changed[relative] = __import__("hashlib").sha256(path.read_bytes()).hexdigest()
    harness_tasks.install_checker_adapter(CheckerAdapterV1.load(root, pinned=changed))
    with pytest.raises(ValueError, match="FROZEN_CHECKER_ADAPTER_CHANGED"):
        prepare(ROOT, store, pricing_fixture())


def test_cli_refuses_an_altered_corpus_before_any_store_exists(corpus, tmp_path, monkeypatch):
    root = copied_corpus(corpus, tmp_path / "corpus")
    path = root / CORPUS_LAYOUT / sorted(PINNED_FILES)[0]
    path.write_bytes(path.read_bytes() + b"\n")

    def forbidden(*args, **kwargs):
        pytest.fail("an altered corpus must refuse before resource construction")

    monkeypatch.setattr(harness_cli, "HarnessStore", forbidden)
    previous = harness_tasks.installed_checker_adapter()
    try:
        with pytest.raises(CheckerAdapterRefusal):
            harness_cli.main(["run", "--output", str(tmp_path / "campaign"),
                              "--prices", "absent.json", "--pricing-evidence", "absent.json",
                              "--checker-corpus", str(root)])
    finally:
        harness_tasks.install_checker_adapter(previous)
    assert not (tmp_path / "campaign").exists()


def test_cli_installs_the_adapter_from_the_environment(corpus, tmp_path, monkeypatch):
    monkeypatch.setenv("WOLAND_HARNESS_CHECKER_CORPUS", str(corpus))
    seen = {}

    def stop(*args, **kwargs):
        seen["adapter"] = harness_tasks.installed_checker_adapter()
        raise RuntimeError("stop after composition")

    monkeypatch.setattr(harness_cli, "HarnessStore", stop)
    previous = harness_tasks.installed_checker_adapter()
    try:
        with pytest.raises(RuntimeError, match="stop after composition"):
            harness_cli.main(["run", "--output", str(tmp_path / "campaign"),
                              "--prices", "absent.json", "--pricing-evidence", "absent.json"])
    finally:
        harness_tasks.install_checker_adapter(previous)
    assert seen["adapter"].digest == CheckerAdapterV1.load(corpus).digest
    assert json.dumps(seen["adapter"].record(), sort_keys=True)
