"""Operad anti-pattern hunter package (canonical Moscow Operads home).

AuthorityEffect: None.
"""

from .lean_comment_stripper import strip_lean_comments_by_line
from .scanner import PatternFinding, ScanReceipt, run_hunter, scan_file

__all__ = [
    "PatternFinding",
    "ScanReceipt",
    "run_hunter",
    "scan_file",
    "strip_lean_comments_by_line",
]

