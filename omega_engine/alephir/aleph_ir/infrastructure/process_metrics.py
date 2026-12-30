"""Peak resident memory where the platform reports it (infrastructure).

AuthorityEffect: None.

`resource` exists only on POSIX.  On Windows the peak is reported as None
(not measured), never as 0.
"""
from __future__ import annotations

import sys

try:
    import resource as _resource
except ImportError:  # Windows
    _resource = None


def peak_rss_kb(children: bool = False) -> int | None:
    """ru_maxrss in KiB (macOS reports bytes and is scaled), or None."""
    if _resource is None:
        return None
    who = _resource.RUSAGE_CHILDREN if children else _resource.RUSAGE_SELF
    peak = _resource.getrusage(who).ru_maxrss
    return peak // 1024 if sys.platform == "darwin" else peak
