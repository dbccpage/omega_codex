from __future__ import annotations

import argparse
import ast
import re
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import yaml
from omega_engine.moscow.operads.skill_operad.skill_compiler import hook_compiler, rule_scope
from .rule_gate_support import (
    DEFAULT_REGISTRY,
    FENCE_OPEN,
    HEADER_LINE,
    INVARIANT_ID,
    MARKDOWN_LINK,
    REGISTER_HEADING,
    REGISTER_TABLE_HEADER,
    RULE_FILENAME,
    RuleTree,
    SKIPPED_LINK_PREFIXES,
    STATUSES,
    _RUST_COMMENT_OR_STRING,
    _check_enforcement,
    _claim_invariant,
    _decoded,
    _defines_symbol,
    _invariants,
    _lf,
    _register_row_findings,
    _register_section_end,
    _register_table,
    _relative_link_exists,
    _require,
    _strip_rust_comments_and_strings,
    _validate_invariants,
    check_host_parity,
    check_hygiene,
    check_links,
    check_ownership,
    check_register_documents,
    check_registration,
    check_size,
    check_taxonomy,
    load_registry,
    main,
    read_rule_tree,
    render_register_table,
    repo_root_from,
    run_gate,
    strip_fenced_code,
    write_register,
)
from .rule_gate_finding import Finding


@dataclass(frozen=True)
class GateReport:
    findings: tuple[Finding, ...]
    rule_count: int
    status_counts: tuple[tuple[str, int], ...]
    always_loaded_bytes: int = 0

    @property
    def passed(self) -> bool:
        return not self.findings
