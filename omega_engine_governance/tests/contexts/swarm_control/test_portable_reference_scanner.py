from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.portable_reference_scanner import (
    NonPortableReferenceError,
    scan_text_for_portable_references,
)


def test_portable_reference_scanner_clean() -> None:
    clean_text = """
    # Normal portable python file
    import os
    from pathlib import Path

    def foo():
        return Path("omega_engine/domain/foo.py")
    """
    report = scan_text_for_portable_references("clean.py", clean_text)
    assert report.is_clean is True
    assert len(report.hits) == 0


def test_portable_reference_scanner_detects_windows_uri() -> None:
    dirty_text = """
    # Bad reference
    path = "file:///c:/Users/someone/repo/file.py"
    """
    report = scan_text_for_portable_references("dirty.py", dirty_text)
    assert report.is_clean is False
    assert len(report.hits) == 2  # matches file:///c: and c:\Users\someone


def test_portable_reference_scanner_strict_mode_raises() -> None:
    dirty_text = """
    path = "file:///C:/Workspace/test.py"
    """
    with pytest.raises(NonPortableReferenceError, match="Strict scan failed"):
        scan_text_for_portable_references("strict.py", dirty_text, strict=True)
