from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[5]))
    __package__ = "omega_engine.moscow.operads.skill_operad.skill_compiler"
"Rule gate: checks the host rule trees against the machine-readable rule register.\n\nThe register is ``skill_operad/yaml/rules_registry.yaml``; the law it enforces is\n``rules/core/rl_rules_as_code_registry.md``. Each check returns typed findings, and\n``run_gate`` reports invariant counts by status so the share of rules that are still\n``CANDIDATE`` (prose without an executable check) stays visible.\n\nAuthorityEffect: None. Reads the tree; only ``--write-register`` and ``--write-scope`` edit\nfiles: the register table inside the register documents, and the ``paths`` frontmatter of\nregistered rule files (see ``rule_scope``).\n"
import argparse
import ast
import re
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import yaml

if __package__ in (None, ""):
    _repository_root = next(
        (
            parent
            for parent in Path(__file__).resolve().parents
            if (parent / "omega_engine/moscow/operads/domain/operad/operad.py").is_file()
        ),
        None,
    )
    if _repository_root is not None and str(_repository_root) not in sys.path:
        sys.path.insert(0, str(_repository_root))
from omega_engine.moscow.operads.skill_operad.skill_compiler import hook_compiler, rule_scope
from .rule_gate_support import DEFAULT_REGISTRY
from .rule_gate_support import REGISTER_HEADING
from .rule_gate_support import REGISTER_TABLE_HEADER
from .rule_gate_support import STATUSES
from .rule_gate_support import INVARIANT_ID
from .rule_gate_support import RULE_FILENAME
from .rule_gate_support import HEADER_LINE
from .rule_gate_support import MARKDOWN_LINK
from .rule_gate_support import FENCE_OPEN
from .rule_gate_support import SKIPPED_LINK_PREFIXES
from .rule_gate_support import RuleTree
from .rule_gate_support import _lf
from .registry_error import RegistryError
from .rule_gate_finding import Finding
from .gate_report import GateReport
from .rule_gate_support import _require
from .rule_gate_support import _validate_invariants
from .rule_gate_support import load_registry
from .rule_gate_support import _invariants
from .rule_gate_support import read_rule_tree
from .rule_gate_support import _decoded
from .rule_gate_support import check_registration
from .rule_gate_support import check_size
from .rule_gate_support import check_hygiene
from .rule_gate_support import strip_fenced_code
from .rule_gate_support import _relative_link_exists
from .rule_gate_support import check_links
from .rule_gate_support import check_taxonomy
from .rule_gate_support import _RUST_COMMENT_OR_STRING
from .rule_gate_support import _strip_rust_comments_and_strings
from .rule_gate_support import _defines_symbol
from .rule_gate_support import _check_enforcement
from .rule_gate_support import _claim_invariant
from .rule_gate_support import check_ownership
from .rule_gate_support import check_host_parity
from .rule_gate_support import _register_table
from .rule_gate_support import _register_section_end
from .rule_gate_support import _register_row_findings
from .rule_gate_support import render_register_table
from .rule_gate_support import check_register_documents
from .rule_gate_support import write_register
from .rule_gate_support import run_gate
from .rule_gate_support import repo_root_from
from .rule_gate_support import main

if __name__ == "__main__":
    sys.exit(main())
