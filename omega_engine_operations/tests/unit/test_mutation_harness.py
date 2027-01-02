"""The harness's own failure modes, each found by a review of it.

A mutation harness is the one tool whose bugs are invisible: it reports on other
code, so a wrong answer looks like a finding about the subject rather than a
defect in the instrument. Every test here pins a way it lied or could lie.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from omega_engine_operations.use_cases.verification.mutation_harness import (
    JOURNAL_NAME,
    PYTEST_BATCH_SIZE,
    Mutant,
    _dirty_targets,
    _dirty_tree,
    _head_sha,
    _parse,
    _pytest_batches,
    load_results,
    run_mutant,
    save_results,
)

#: Written as a constant so no fixture below needs a newline escape.
NEWLINE = chr(10)


def _write(path: Path, text: str) -> Path:
    """Write with LF endings, explicitly.

    `write_text` translates "\n" to os.linesep, so on Windows the first draft
    of these tests produced CRLF files that no catalogue anchor could match --
    every mutant reported ANCHOR and the tests passed for the wrong reason.
    Source files in the repository are LF because git normalises them; a
    fixture must say so rather than inherit the platform.
    """
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))
    return path


class TestTheJournalIsAlwaysCleared:
    """A journal outliving a restored file makes the NEXT run lie.

    `check_no_orphaned_mutation` reads the journal and refuses with "an
    interrupted run left M19 applied to ..." -- about a file that is
    byte-identical to HEAD. The operator is told something false and must
    delete the journal by hand.
    """

    def test_a_failed_readback_leaves_no_journal(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """The exact path that orphaned a journal.

        The guard returns from inside the `try`, so the cleanup that used to
        sit after the block was skipped: the file was restored and the journal
        survived, and the next run refused with "an interrupted run left T01
        applied" about a file byte-identical to HEAD.

        The mismatch is forced by swallowing the write, which is what an
        undiagnosed write-visibility transient would look like from here.
        """
        target = _write(tmp_path / "subject.py", "VALUE = 1\n")
        mutant = Mutant(
            mutant_id="T01",
            intent="a mutation that never reaches the disk it was written to",
            target="subject.py",
            anchor="VALUE = 1\n",
            applied="VALUE = 2\n",
        )

        real_write = Path.write_bytes
        swallowed = {"done": False}

        def maybe_write(self, data):
            if self == target and not swallowed["done"]:
                swallowed["done"] = True
                return len(data)
            return real_write(self, data)

        monkeypatch.setattr(Path, "write_bytes", maybe_write)
        result = run_mutant(mutant, root=tmp_path, default_tests=("--version",))

        assert result.status == "ANCHOR", "an unwritten mutation ran no experiment"
        assert not result.counts_toward_denominator
        assert target.read_bytes() == b"VALUE = 1\n"
        assert not (tmp_path / JOURNAL_NAME).exists(), (
            "a journal beside a correctly restored file makes the next run "
            "refuse with a false statement"
        )

    def test_a_runner_that_explodes_still_clears_the_journal(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        target = _write(tmp_path / "subject.py", "VALUE = 1\n")
        mutant = Mutant(
            mutant_id="T02",
            intent="the runner raises before any result is parsed",
            target="subject.py",
            anchor="VALUE = 1\n",
            applied="VALUE = 2\n",
        )

        def boom(*args, **kwargs):
            raise OSError("cargo is not on PATH")

        monkeypatch.setattr(subprocess, "run", boom)
        with pytest.raises(OSError):
            run_mutant(mutant, root=tmp_path, default_tests=("x",))

        assert target.read_bytes() == b"VALUE = 1\n"
        assert not (tmp_path / JOURNAL_NAME).exists()


class TestTheCleanCheckFailsClosed:
    def test_staged_changes_count_as_dirty(self, tmp_path: Path) -> None:
        """`git diff` alone reports only UNSTAGED changes.

        A target edited and `git add`ed read as clean, so the harness mutated
        on top of uncommitted work and recorded tree_dirty: false -- and the
        restore proof then means only "put back what it found".
        """
        subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
        subprocess.run(["git", "config", "user.email", "t@t"], cwd=tmp_path, check=True)
        subprocess.run(["git", "config", "user.name", "t"], cwd=tmp_path, check=True)
        _write(tmp_path / "subject.py", "VALUE = 1\n")
        subprocess.run(["git", "add", "."], cwd=tmp_path, check=True)
        subprocess.run(["git", "commit", "-qm", "init"], cwd=tmp_path, check=True)

        _write(tmp_path / "subject.py", "VALUE = 2\n")
        subprocess.run(["git", "add", "subject.py"], cwd=tmp_path, check=True)

        mutant = Mutant(
            mutant_id="T03", intent="x" * 50, target="subject.py",
            anchor="a", applied="b",
        )
        assert _dirty_targets(tmp_path, [mutant]) == ["subject.py"]

    def test_git_being_unavailable_is_reported_dirty_not_clean(
        self, tmp_path: Path
    ) -> None:
        # Not a git repository at all. Returning "nothing is dirty" because git
        # could not be consulted is an absence of evidence read as evidence of
        # absence -- the direction this harness must never move.
        mutant = Mutant(
            mutant_id="T04", intent="x" * 50, target="subject.py",
            anchor="a", applied="b",
        )
        dirty = _dirty_targets(tmp_path, [mutant])
        assert dirty, "a harness that cannot consult git must not report clean"

    def test_non_target_changes_make_the_evidence_tree_dirty(
        self, tmp_path: Path
    ) -> None:
        subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
        subprocess.run(["git", "config", "user.email", "t@t"], cwd=tmp_path, check=True)
        subprocess.run(["git", "config", "user.name", "t"], cwd=tmp_path, check=True)
        _write(tmp_path / "subject.py", "VALUE = 1\n")
        subprocess.run(["git", "add", "subject.py"], cwd=tmp_path, check=True)
        subprocess.run(["git", "commit", "-qm", "init"], cwd=tmp_path, check=True)

        _write(tmp_path / "uncommitted_test.py", "assert True\n")

        assert any("uncommitted_test.py" in line for line in _dirty_tree(tmp_path))


class TestPytestExecutionIsBounded:
    def test_explicit_files_are_partitioned_without_loss(self) -> None:
        selection = tuple(f"test_{index}.py" for index in range(8))
        batches = _pytest_batches(selection)

        assert all(1 <= len(batch) <= PYTEST_BATCH_SIZE for batch in batches)
        assert tuple(item for batch in batches for item in batch) == selection

    def test_a_directory_selection_is_a_setup_failure(self, tmp_path: Path) -> None:
        _write(tmp_path / "subject.py", "VALUE = 1\n")
        (tmp_path / "tests").mkdir()
        mutant = Mutant(
            mutant_id="T05",
            intent="a directory selection would run an unbounded pytest sweep",
            target="subject.py",
            anchor="VALUE = 1\n",
            applied="VALUE = 2\n",
        )

        result = run_mutant(mutant, root=tmp_path, default_tests=("tests",))

        assert result.status == "ANCHOR"
        assert not result.counts_toward_denominator
        assert "whole-directory" in result.detail
        assert (tmp_path / "subject.py").read_bytes() == b"VALUE = 1\n"


class TestResultsAreNeverTruncated:
    def test_full_repository_head_round_trips_same_commit_results(
        self, tmp_path: Path
    ) -> None:
        """Use this repository's real commit, not a mocked or abbreviated ID."""
        root = Path(__file__).resolve().parents[3]
        expected_head = subprocess.run(
            ["git", "log", "-1", "--format=%H"],
            cwd=root,
            capture_output=True,
            text=True,
            check=True,
            timeout=10,
        ).stdout.strip()
        assert len(expected_head) in {40, 64}
        assert set(expected_head) <= set("0123456789abcdef")

        head = _head_sha(root)
        assert head == expected_head
        path = tmp_path / "results.json"
        prior = {"M01": {"mutant_id": "M01", "status": "killed"}}
        save_results(path, head, "fixture.catalogue", prior)

        assert json.loads(path.read_text(encoding="utf-8"))["head_sha"] == expected_head
        assert load_results(path, _head_sha(root)) == prior

    def test_loading_announces_an_unreadable_file(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        path = _write(tmp_path / "results.json", "{ not json")
        assert load_results(path, "abc123") == {}
        assert "unreadable" in capsys.readouterr().out

    def test_a_head_mismatch_announces_rather_than_merging(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        path = tmp_path / "results.json"
        save_results(path, "old_sha", "cat", {"M01": {"mutant_id": "M01"}})
        assert load_results(path, "new_sha") == {}
        assert "not" in capsys.readouterr().out

    def test_matching_head_returns_prior_records(self, tmp_path: Path) -> None:
        path = tmp_path / "results.json"
        save_results(path, "sha", "cat", {"M01": {"mutant_id": "M01"}})
        assert set(load_results(path, "sha")) == {"M01"}

    def test_a_single_mutant_run_does_not_overwrite_the_record(
        self, tmp_path: Path
    ) -> None:
        """`--only` is the natural way to re-check one mutant.

        Prior records used to load only under --resume, so `--only M12 --json
        <the committed evidence>` replaced 23 rows with one -- and the file
        still carried a valid schema and a matching head_sha, so nothing
        downstream could tell it had been truncated.
        """
        path = tmp_path / "results.json"
        prior = {f"M{i:02}": {"mutant_id": f"M{i:02}"} for i in range(1, 24)}
        save_results(path, "sha", "cat", prior)

        done = load_results(path, "sha")
        done["M12"] = {"mutant_id": "M12", "status": "killed"}
        save_results(path, "sha", "cat", done)

        body = json.loads(path.read_text(encoding="utf-8"))
        assert len(body["results"]) == 23, "re-running one mutant kept the other 22"
        assert body["tree_dirty"] is False


class TestARunThatDidNotFinishIsNotASurvivor:
    """The third instance of the same fail-open shape.

    The ANSI bug reported every mutant as surviving because `^FAILED` never
    matched a coloured line. The read-back guard was added because an unwritten
    mutation reported the same way. This is the remaining hole: pytest that
    dies without emitting a summary produces zero FAILED lines, and zero parsed
    failures was read as zero failures.

    It is not hypothetical -- two long sequences produced a false survivor at
    roughly the same position, which is what a resource-exhausted run looks
    like from inside the parser.
    """

    def test_a_finished_run_with_failures_parses_them(self) -> None:
        output = NEWLINE.join(
            ["FAILED a/b.py::t - boom", "3 failed, 619 passed in 37.28s"]
        )
        failures, errors = _parse("pytest", output)
        assert failures == ("a/b.py::t",)
        assert errors == ()

    def test_a_finished_clean_run_is_a_genuine_survivor(self) -> None:
        # The discriminating half: a real green run must still be a survivor,
        # or the check below would convert every kill-less run into an error.
        assert _parse("pytest", "622 passed in 35.10s") == ((), ())

    def test_named_failures_without_a_summary_sentence_still_count(self) -> None:
        # Witnessed with pytest --no-header: the -rf names were present and
        # the "N failed, M passed" sentence was absent. That is a kill.
        output = NEWLINE.join(
            [
                "F                                                                    [100%]",
                "FAILED omega_engine/moscow/woland/tests/test_models.py::test_request_refuses_unnormalized_objective",
            ]
        )
        failures, errors = _parse("pytest", output)
        assert failures == (
            "omega_engine/moscow/woland/tests/test_models.py::test_request_refuses_unnormalized_objective",
        )
        assert errors == ()

    def test_a_progress_bar_without_failures_is_not_a_survivor(self) -> None:
        _, errors = _parse("pytest", "............                                                             [100%]")
        assert errors, "a progress bar alone does not show that the suite finished"

    def test_a_crashed_run_is_an_error_not_a_survivor(self) -> None:
        output = NEWLINE.join(["Traceback (most recent call last)", "MemoryError"])
        _, errors = _parse("pytest", output)
        assert errors, "no summary means the suite did not finish"

    def test_empty_output_is_an_error(self) -> None:
        _, errors = _parse("pytest", "")
        assert errors

    def test_cargo_has_always_had_this_check(self) -> None:
        # Recorded so the asymmetry that caused this cannot quietly return:
        # the cargo branch refused a resultless run from the start, and the
        # pytest branch did not.
        _, errors = _parse("cargo", "warning: unused import")
        assert errors
