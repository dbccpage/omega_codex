from __future__ import annotations

import pytest

from omega_engine.moscow.govt.domain.swarm_control.git_object_address import (
    UnsafeGitAddress,
    parse_blob_spec,
    safe_blob_read,
)


def test_rev_path_rejected():
    with pytest.raises(UnsafeGitAddress) as e:
        parse_blob_spec("HEAD:foo/bar.py")
    assert e.value.residual == "UNSAFE_REV_PATH_ARGV"


def test_safe_form_accepted():
    r = safe_blob_read("HEAD", "foo/bar.py")
    argv = r.as_argv()
    # Usable: single object arg, not `cat-file -p REV -- PATH` (exits 129)
    assert argv == ["git", "cat-file", "-p", "HEAD:foo/bar.py"]
    assert "--" not in argv


def test_cat_file_not_too_many_args_shape():
    """P2: argv must not be git cat-file -p HEAD -- README.md."""
    r = safe_blob_read("HEAD", "README.md")
    argv = r.as_argv()
    assert argv[0:3] == ["git", "cat-file", "-p"]
    assert len(argv) == 4
    assert argv[3] == "HEAD:README.md"
