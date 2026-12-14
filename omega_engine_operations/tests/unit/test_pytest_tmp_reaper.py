"""The pytest scratch-tree reaper.

Written after the tree under `pytest-of-<user>/` reached 47.51 GB across
1,040,743 files and filled the system disk mid-sprint, stopping the tests, git,
and the tooling trying to diagnose it.

The reaper deletes directories, so the tests that matter most here are the ones
proving what it will *not* delete.
"""

from __future__ import annotations

import importlib.util
import shutil
import sys
from pathlib import Path

import pytest

MODULE_PATH = Path(__file__).resolve().parents[2] / "domain/cicd/pytest_tmp_reaper.py"
SPEC = importlib.util.spec_from_file_location("pytest_tmp_reaper_test", MODULE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MODULE_PATH}")
reaper = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = reaper
SPEC.loader.exec_module(reaper)


def _base(tmp_path: Path, runs: int, *, name: str = "pytest-of-tester") -> Path:
    base = tmp_path / name
    base.mkdir()
    for index in range(runs):
        run = base / f"pytest-{index}"
        run.mkdir()
        (run / "scratch.txt").write_text(str(index), encoding="utf-8")
    return base


# --------------------------------------------------------------------------
# What it refuses to touch
# --------------------------------------------------------------------------


def test_a_directory_not_named_like_a_pytest_base_is_refused(tmp_path: Path) -> None:
    """The single assertion standing between this module and a real tree."""
    victim = tmp_path / "source"
    victim.mkdir()
    (victim / "pytest-0").mkdir()

    with pytest.raises(reaper.ReaperRefusal) as excinfo:
        reaper.stale_run_directories(victim)
    assert excinfo.value.code == "NOT_A_PYTEST_BASE"


def test_the_refusal_names_the_directory_it_declined(tmp_path: Path) -> None:
    victim = tmp_path / "omega_engine"
    victim.mkdir()
    with pytest.raises(reaper.ReaperRefusal) as excinfo:
        reaper.reap(victim)
    assert "omega_engine" in excinfo.value.detail


def test_a_negative_retention_count_is_refused(tmp_path: Path) -> None:
    base = _base(tmp_path, 5)
    with pytest.raises(reaper.ReaperRefusal) as excinfo:
        reaper.stale_run_directories(base, keep=-1)
    assert excinfo.value.code == "NEGATIVE_KEEP"


def test_unnumbered_entries_are_never_reaped(tmp_path: Path) -> None:
    """`pytest-current` points at a run; deleting it reclaims nothing."""
    base = _base(tmp_path, 5)
    (base / "pytest-current").mkdir()
    (base / "garbage").mkdir()
    (base / "loose_file.txt").write_text("x", encoding="utf-8")

    stale = reaper.stale_run_directories(base, keep=0)
    names = {path.name for path in stale}
    assert names == {f"pytest-{i}" for i in range(5)}


@pytest.mark.parametrize("name", ["pytest-", "pytest-abc", "pytest-1a", "pytest"])
def test_names_that_are_not_run_directories_are_not_matched(name: str) -> None:
    assert reaper.run_number(Path(name)) is None


def test_a_run_number_is_read_from_the_name(tmp_path: Path) -> None:
    assert reaper.run_number(Path("pytest-0")) == 0
    assert reaper.run_number(Path("pytest-1041")) == 1041


# --------------------------------------------------------------------------
# The retention policy
# --------------------------------------------------------------------------


def test_the_newest_runs_survive_and_the_rest_are_stale(tmp_path: Path) -> None:
    base = _base(tmp_path, 10)
    stale = reaper.stale_run_directories(base, keep=3)
    assert {path.name for path in stale} == {f"pytest-{i}" for i in range(7)}


def test_ordering_is_by_run_number_not_modification_time(tmp_path: Path) -> None:
    """An interrupted run can leave a newer mtime on an older directory."""
    base = _base(tmp_path, 5)
    oldest = base / "pytest-0"
    (oldest / "scratch.txt").write_text("touched last", encoding="utf-8")

    kept = [path for _, path in reaper.run_directories(base)[:2]]
    assert {path.name for path in kept} == {"pytest-4", "pytest-3"}
    assert oldest in reaper.stale_run_directories(base, keep=2)


def test_a_tree_within_the_retention_count_is_left_alone(tmp_path: Path) -> None:
    base = _base(tmp_path, 2)
    report = reaper.reap(base, keep=3)
    assert report.removed == ()
    assert len(report.kept) == 2
    assert (base / "pytest-0").is_dir()


def test_an_absent_base_is_not_an_error(tmp_path: Path) -> None:
    """Nothing to reap on a machine that has not run pytest yet."""
    assert reaper.run_directories(tmp_path / "pytest-of-nobody") == []


# --------------------------------------------------------------------------
# Deleting, and failing to delete
# --------------------------------------------------------------------------


def test_reaping_removes_the_stale_directories_from_disk(tmp_path: Path) -> None:
    base = _base(tmp_path, 6)
    report = reaper.reap(base, keep=2, remover=shutil.rmtree)

    assert report.reclaimed_count == 4
    for index in range(4):
        assert not (base / f"pytest-{index}").exists()
    for index in (4, 5):
        assert (base / f"pytest-{index}").is_dir()


def test_a_directory_that_cannot_be_removed_is_reported_not_swallowed(
    tmp_path: Path,
) -> None:
    """The exact condition that produced the 47 GB tree.

    A reap that reported success while leaving directories behind would
    reproduce the original fault and hide it at the same time.
    """
    base = _base(tmp_path, 5)
    locked = base / "pytest-0"

    def remover(path: Path) -> None:
        if path == locked:
            raise OSError("handle still open")
        shutil.rmtree(path)

    report = reaper.reap(base, keep=1, remover=remover)

    assert len(report.failed) == 1
    failed_path, detail = report.failed[0]
    assert failed_path == locked
    assert "handle still open" in detail
    # The other three were still reclaimed: one locked run does not stop the rest.
    assert report.reclaimed_count == 3
    assert locked.is_dir()


def test_the_report_states_all_three_counts(tmp_path: Path) -> None:
    base = _base(tmp_path, 5)
    report = reaper.reap(base, keep=2, remover=shutil.rmtree)
    rendered = report.render()
    assert "removed=3" in rendered
    assert "failed=0" in rendered
    assert "kept=2" in rendered


def test_default_base_matches_pytest_own_layout(tmp_path: Path) -> None:
    assert reaper.default_base(tmp_path, "tester").name == "pytest-of-tester"


def test_default_retention_matches_pytest_own_default() -> None:
    """This module changes whether the policy runs, never what the policy is."""
    assert reaper.DEFAULT_KEEP == 3


# --------------------------------------------------------------------------
# Bounding the work
#
# The first version of this reaper ran synchronously and unbounded in
# `pytest_configure`. Against the real backlog it hung a test session past two
# minutes with no output -- `rmtree` on one enormous run directory. A session
# must never wait on housekeeping, so the work is capped and moved off-thread.
# --------------------------------------------------------------------------


def test_a_limit_caps_how_many_directories_one_session_pays_for(
    tmp_path: Path,
) -> None:
    base = _base(tmp_path, 20)
    stale = reaper.stale_run_directories(base, keep=3, limit=2)
    assert len(stale) == 2


def test_a_capped_reap_drains_the_oldest_first(tmp_path: Path) -> None:
    """Oldest-first: the end of the backlog least likely to be wanted."""
    base = _base(tmp_path, 10)
    stale = reaper.stale_run_directories(base, keep=3, limit=3)
    assert [path.name for path in stale] == ["pytest-0", "pytest-1", "pytest-2"]


def test_repeated_capped_reaps_drain_a_backlog(tmp_path: Path) -> None:
    """A bounded reap still converges; it just takes several sessions."""
    base = _base(tmp_path, 9)  # 9 runs, keep 3 -> 6 are stale

    reaper.reap(base, keep=3, limit=2, remover=shutil.rmtree)
    assert len(reaper.run_directories(base)) == 7  # two gone, not all six

    reaper.reap(base, keep=3, limit=2, remover=shutil.rmtree)
    assert len(reaper.run_directories(base)) == 5

    reaper.reap(base, keep=3, limit=2, remover=shutil.rmtree)
    remaining = sorted(path.name for _, path in reaper.run_directories(base))
    assert remaining == ["pytest-6", "pytest-7", "pytest-8"]

    # And it stops there: further sessions have nothing left to reclaim.
    reaper.reap(base, keep=3, limit=2, remover=shutil.rmtree)
    assert len(reaper.run_directories(base)) == 3


def test_a_negative_limit_is_refused(tmp_path: Path) -> None:
    base = _base(tmp_path, 5)
    with pytest.raises(reaper.ReaperRefusal) as excinfo:
        reaper.stale_run_directories(base, keep=1, limit=-1)
    assert excinfo.value.code == "NEGATIVE_LIMIT"


def test_a_stale_tree_without_a_remover_is_unbound(tmp_path: Path) -> None:
    base = _base(tmp_path, 5)
    with pytest.raises(RuntimeError, match="DOMAIN_DISK_REMOVER_UNBOUND"):
        reaper.reap(base, keep=1)


def test_a_zero_limit_removes_nothing(tmp_path: Path) -> None:
    base = _base(tmp_path, 5)
    report = reaper.reap(base, keep=1, limit=0)
    assert report.removed == ()
    assert len(reaper.run_directories(base)) == 5


def test_the_session_cap_is_one_more_than_a_session_creates(tmp_path: Path) -> None:
    """A session creates one run directory; removing two holds the line."""
    assert reaper.MAX_REAPS_PER_SESSION == 2


def test_the_background_reap_does_not_block_the_caller(tmp_path: Path) -> None:
    """The property the synchronous version failed to have."""
    base = _base(tmp_path, 8)
    thread = reaper.reap_in_background(base, keep=3, limit=2, remover=shutil.rmtree)
    assert thread.daemon, "a test run must not be held open by housekeeping"
    thread.join(timeout=30)
    assert not thread.is_alive()
    assert len(reaper.run_directories(base)) == 6


def test_the_background_reap_returns_a_refusal(tmp_path: Path) -> None:
    """A surprising basetemp must not raise on the caller, and must not look like success."""
    victim = tmp_path / "not-a-pytest-base"
    victim.mkdir()
    thread = reaper.reap_in_background(victim, keep=3, limit=2)
    thread.join(timeout=30)
    assert not thread.is_alive()
    assert victim.is_dir()
    error = thread.reap_outcome["error"]
    assert isinstance(error, reaper.ReaperRefusal)
    assert error.code == "NOT_A_PYTEST_BASE"
