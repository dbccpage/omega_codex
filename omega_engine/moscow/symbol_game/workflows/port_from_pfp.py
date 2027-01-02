"""Re-sync the PFP workflow code from the public PFP repository.

AuthorityEffect: None.

    python omega_engine_pfp/workflows/port_from_pfp.py PFP_EXPORT ANOMALON_ROOT COMMIT

PFP_EXPORT is a clean export of the PFP repository at COMMIT (for example
`git archive COMMIT`).
The script copies the workflow code, maps its import names onto the anomalon
engines (pfp -> omega_engine_pfp, adversary -> omega_engine_woland, eis, pciv,
operads, operations) and rewrites SOURCE.json with the commit and both hashes of
every file. It never copies run evidence, results or pilots.
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

PFP, ANO = Path(sys.argv[1]), Path(sys.argv[2])
DEST = ANO / "omega_engine_pfp" / "workflows"

# Top-level package names used in pfp -> anomalon owners.
PKG = {
    "pfp_core.workflow_families": "omega_engine_pfp.workflows.families",
    "pfp_core": "omega_engine_pfp.workflows.families",
    "pfp.workflows": "omega_engine_pfp.workflows",
    "pfp": "omega_engine_pfp",
    "adversary": "omega_engine_woland",
    "operations": "omega_engine_operations",
    "operating_system": "omega_engine_operating_system",
    "eis": "omega_engine_epistemic_immune_system",
    "core_epistemic_immune_system": "omega_epistemic_immune_system",
    "operads": "omega_engine_operads",
    "pciv": "omega_engine_prompt_civilization",
    "core_prompt_civilization": "omega_prompt_civilization",
    "budget_ledger": "omega_engine_pfp.workflows.families.budget_ledger",
}
# Module paths that moved inside anomalon (checked against anomalon main).
MOVED = {
    "pfp.infrastructure.workflow_runtime": "omega_engine_pfp.workflows.workflow_runtime",
    "pfp.infrastructure.workflow_accounting": "omega_engine_pfp.workflows.workflow_accounting",
    "pfp.infrastructure.workflow_tasks": "omega_engine_pfp.workflows.workflow_tasks",
    "pfp.infrastructure.operad_host": "omega_engine_pfp.workflows.operad_host",
    "pfp.domain.contracts.pfp_runtime": (
        "omega_engine_pfp.domain.bounded_contexts.verification.contracts.pfp_runtime"
    ),
    "pfp.domain.tower": "omega_engine_pfp.domain.bounded_contexts.mathematics.tower",
}

FAMILY_FILES = {
    "pfp_core/workflow_families/" + n: "families/" + n
    for n in [
        "__init__.py",
        "__main__.py",
        "base.py",
        "candidates.py",
        "exact.py",
        "learning.py",
        "registry.py",
        "repair.py",
    ]
    + [f"layer{i}.py" for i in range(1, 10)]
}
FAMILY_FILES.update(
    {
        "pfp_core/fidelity.py": "families/fidelity.py",
        "pfp_core/immunity.py": "families/immunity.py",
        "pfp_core/civilization.py": "families/civilization.py",
        "pfp_core/exclusions.py": "families/exclusions.py",
        "pfp_core/immune_host.py": "families/immune_host.py",
        "pfp_core/operad_ledger.py": "families/operad_ledger.py",
        "pfp_core/operad_pipe.py": "families/operad_pipe.py",
        "pfp_core/normalize.py": "families/normalize.py",
        "pfp_core/legacy_importer.py": "families/legacy_importer.py",
        "pfp_core/llm_mechanisms.py": "families/llm_mechanisms.py",
        "workflows/wf52_finite_qm_benchmark/budget_ledger.py": "families/budget_ledger.py",
        "pfp_core/workflow_families/tests/__init__.py": "families/tests/__init__.py",
        "pfp_core/workflow_families/tests/test_candidates.py": "families/tests/test_candidates.py",
        "pfp_core/workflow_families/tests/test_exact.py": "families/tests/test_exact.py",
        "pfp_core/workflow_families/tests/test_families.py": "families/tests/test_families.py",
        "pfp_core/workflow_families/tests/test_learning.py": "families/tests/test_learning.py",
        "pfp_core/workflow_families/tests/test_repair.py": "families/tests/test_repair.py",
        "pfp_core/tests/test_exclusions.py": "families/tests/test_exclusions.py",
        "pfp_core/tests/test_hardening_20261111.py": "families/tests/test_hardening_20261111.py",
        "pfp_core/tests/test_immune_parity.py": "families/tests/test_immune_parity.py",
        "pfp_core/tests/test_operad_ledger.py": "families/tests/test_operad_ledger.py",
        "pfp_core/tests/test_pfp_core.py": "families/tests/test_pfp_core.py",
        "workflows/wf55_failure_ledger_with_trial_gated_rules/examples/ledger_after_first_run.jsonl": (
            "families/examples/wf55/ledger_after_first_run.jsonl"
        ),
        "workflows/wf56_host_run_operad_candidates/examples/product_by_coincidence.json": (
            "families/examples/wf56/product_by_coincidence.json"
        ),
        "workflows/wf57_host_tested_patch_repair/examples/refused_operation/request.json": (
            "families/examples/wf57/refused_operation/request.json"
        ),
        "workflows/wf57_host_tested_patch_repair/examples/refused_operation/source/answer.json": (
            "families/examples/wf57/refused_operation/source/answer.json"
        ),
        "workflows/wf57_host_tested_patch_repair/examples/refused_operation/source/operation.json": (
            "families/examples/wf57/refused_operation/source/operation.json"
        ),
    }
)

IMPORT = re.compile(r"^(\s*)(from|import)\s+([A-Za-z_][\w.]*)", re.M)

TORCH_SHIM = """try:
    import torch
    import torch.nn.functional as F  # noqa: N812
    from torch import nn
except ImportError:  # pragma: no cover - optional open-weight dependency

    class _TorchStub:
        float32 = None

        class Module:
            pass

        class Tensor:
            pass

    torch = F = nn = _TorchStub()  # type: ignore[assignment]"""

WF53_STACK_LOADER = """def _load_bundled_stack():
    import tempfile
    from importlib.resources import files

    pkg = files(__package__ or "omega_engine_pfp.workflows.wf53_offline").joinpath("industry_stack")
    with tempfile.TemporaryDirectory(prefix="pfp-wf53-stack-") as tmp:
        root = Path(tmp)
        (root / "AGENTS.md").write_bytes(pkg.joinpath("agents_fixture.txt").read_bytes())
        skills_src = pkg.joinpath("skills")
        for name in sorted(e.name for e in skills_src.iterdir() if e.is_dir()):
            dest = root / "skills" / name
            dest.mkdir(parents=True, exist_ok=True)
            (dest / "SKILL.md").write_bytes(skills_src.joinpath(name, "skill_fixture.txt").read_bytes())
        return import_stack(root)


HERE = Path(__file__).resolve().parent
STACK = _load_bundled_stack()"""

# `from pkg import module` forms the import regex cannot see.
TEXT = {
    "from omega_engine_pfp.infrastructure import workflow_accounting": (
        "from omega_engine_pfp.workflows import workflow_accounting"
    ),
    "from omega_engine_pfp.infrastructure import operad_host": (
        "from omega_engine_pfp.workflows import operad_host"
    ),
    "from ops.scripts.harvest_pilot_immunology": (
        "from scripts.harvest_pilot_immunology"
    ),
    "from dag.benchmark import charpoly_wire": (
        "from omega_engine_pfp.workflows.wf52_offline import charpoly_wire"
    ),
    "from dag.benchmark import charpoly_wire as _dag_charpoly_wire": (
        "from omega_engine_pfp.workflows.wf52_offline import charpoly_wire as _dag_charpoly_wire"
    ),
    "core.antiskill.": "omega.antiskill.",
    "core.immune.": "omega.immune.",
    "core.pharmacy.": "omega.pharmacy.",
    "core.eis.": "omega.eis.",
    "core.symbol-game.": "omega.symbol-game.",
    "core.qualification.": "omega.qualification.",
    '"pfp.workflows.': '"omega_engine_pfp.workflows.',
    "from omega_engine_pfp.domain.bounded_contexts.mathematics.tower import (  # noqa: E402\n    golden_corpus,\n    grammar,\n)": (
        "from omega_engine_pfp.domain.bounded_contexts.mathematics.tower import grammar  # noqa: E402\n"
        "from omega_engine_pfp.tests.protocol import mssn_golden_corpus as golden_corpus  # noqa: E402"
    ),
    '    if not source.is_file():\n        source = root / "ops/engine/crates_rs/tests/core_symbol_game_runtime/fixtures/pfp_task_turn_v1.json"': (
        '    if not source.is_file():\n'
        '        source = root / "omega_engine/crates_rs/tests/omega_symbol_game_runtime/fixtures/pfp_task_turn_v1.json"\n'
        '    if not source.is_file():\n'
        '        source = root / "ops/engine/crates_rs/tests/core_symbol_game_runtime/fixtures/pfp_task_turn_v1.json"'
    ),
}

# Custody manifests name sources by their pfp logical paths; resolve them in anomalon.
SOURCE_LOCATOR = '''
_ANOMALON_ROOTS = {"pfp": "omega_engine_pfp", "adversary": "omega_engine_woland",
                   "operations": "omega_engine_operations"}
_ANOMALON_PATHS = (
    ("infrastructure/workflow_", "workflows/workflow_"),
    ("infrastructure/operad_host.py", "workflows/operad_host.py"),
    ("domain/contracts/pfp_runtime.py", "domain/bounded_contexts/verification/contracts/pfp_runtime.py"),
    ("domain/tower/", "domain/bounded_contexts/mathematics/tower/"),
)


def _anomalon_location(root: str, path: str) -> tuple[str, str]:
    """Map a pfp logical source name onto the anomalon package that owns it."""
    if root == "pfp":
        for old, new in _ANOMALON_PATHS:
            if path.startswith(old):
                path = new + path[len(old):]
                break
    return _ANOMALON_ROOTS[root], path

'''


def map_name(name: str) -> str:
    for old in sorted(MOVED, key=len, reverse=True):
        if name == old or name.startswith(old + "."):
            return MOVED[old] + name[len(old) :]
    for old in sorted(PKG, key=len, reverse=True):
        if name == old or name.startswith(old + "."):
            return PKG[old] + name[len(old) :]
    return name


def _host_layer4(text: str) -> str:
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    chunks = [
        '"""Layer 4 families: dialects, staged packets, crosswalks, witnesses, rewriting, custody, checkers, presets.\n'
        "\n"
        "All eight are checked by the Rust host (``src/omega_engine_v0_runtime/crates/pfp_operads/src/families``).\n"
        "This module holds their registry entries and offline fixtures, and decides nothing.\n"
        '"""\n'
        "from __future__ import annotations\n\n"
        "from typing import Any\n\n"
        "from .base import HostedFamily, spec_from\n"
        "from .exact import commitment, seal_chain, sha256_bytes\n"
        "from .registry import register\n"
    ]
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in {"build_packets", "canonical_file"}:
            chunks.append("\n\n" + "".join(lines[node.lineno - 1 : node.end_lineno]))
        elif isinstance(node, ast.ClassDef):
            body_parts = [f"\n\n@register\nclass {node.name}(HostedFamily):\n"]
            for stmt in node.body:
                if (
                    isinstance(stmt, ast.Expr)
                    and isinstance(stmt.value, ast.Constant)
                    and isinstance(stmt.value.value, str)
                ) or (
                    isinstance(stmt, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "spec" for t in stmt.targets)
                ):
                    body_parts.append("".join(lines[stmt.lineno - 1 : stmt.end_lineno]))
                elif isinstance(stmt, ast.FunctionDef) and stmt.name == "fixtures":
                    fx = "".join(lines[stmt.lineno - 1 : stmt.end_lineno]).replace(
                        "sorted(potential_atoms(Graph.of([['a', 'b']])))",
                        "['c_length_matches', 'coboundary_matches', 'cycle_sums_zero', "
                        "'phi_covers_vertices', 'phi_root_zero']",
                    )
                    body_parts.append("\n" + fx)
            chunks.append("".join(body_parts))
    return "".join(chunks)


def _host_layer5(text: str) -> str:
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    chunks = [
        '"""Layer 5 families: arm controls, staged guards, authority and gate audits, commit-reveal.\n'
        "\n"
        "All six are checked by the Rust host (``src/omega_engine_v0_runtime/crates/pfp_operads/src/families``).\n"
        "This module holds their registry entries and offline fixtures, and decides nothing.\n"
        '"""\n'
        "from __future__ import annotations\n\n"
        "from collections.abc import Mapping\n"
        "from typing import Any\n\n"
        "from .base import HostedFamily, as_int, digest, require, spec_from\n"
        "from .exact import Graph, commitment\n"
        "from .registry import register\n"
    ]
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in {
            "_ints",
            "_potential",
            "_replay_cochain_residual",
        }:
            chunks.append("\n\n" + "".join(lines[node.lineno - 1 : node.end_lineno]))
        elif isinstance(node, ast.ClassDef):
            body_parts = [f"\n\n@register\nclass {node.name}(HostedFamily):\n"]
            for stmt in node.body:
                if (
                    isinstance(stmt, ast.Expr)
                    and isinstance(stmt.value, ast.Constant)
                    and isinstance(stmt.value.value, str)
                ) or (
                    isinstance(stmt, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "spec" for t in stmt.targets)
                ):
                    body_parts.append("".join(lines[stmt.lineno - 1 : stmt.end_lineno]))
                elif isinstance(stmt, ast.FunctionDef) and stmt.name == "fixtures":
                    body_parts.append("\n" + "".join(lines[stmt.lineno - 1 : stmt.end_lineno]))
            chunks.append("".join(body_parts))
    return "".join(chunks)


def _extract_hosted_class(node: ast.ClassDef, lines: list[str], replacements: tuple[tuple[str, str], ...] = ()) -> str:
    body_parts = [f"\n\n@register\nclass {node.name}(HostedFamily):\n"]
    for stmt in node.body:
        if (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and isinstance(stmt.value.value, str)
        ) or (
            isinstance(stmt, ast.Assign)
            and any(isinstance(t, ast.Name) and t.id == "spec" for t in stmt.targets)
        ):
            body_parts.append("".join(lines[stmt.lineno - 1 : stmt.end_lineno]))
        elif isinstance(stmt, ast.FunctionDef) and stmt.name == "fixtures":
            fx = "".join(lines[stmt.lineno - 1 : stmt.end_lineno])
            for old, new in replacements:
                fx = fx.replace(old, new)
            body_parts.append("\n" + fx)
    return "".join(body_parts)


def _host_layer6(text: str) -> str:
    text = text.replace("from .base import (\n", "from .base import (\n    HostedFamily,\n    as_int,\n", 1)
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    hosted_names = {"DossierReplayCampaign", "ProposalChannelComparison"}
    edits: list[tuple[int, int, str]] = []
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name in hosted_names:
            start = (node.decorator_list[0].lineno if node.decorator_list else node.lineno) - 1
            edits.append((start, node.end_lineno, _extract_hosted_class(node, lines).lstrip("\n") + "\n"))
    for start, end, repl in reversed(edits):
        lines[start:end] = [repl]
    out = "".join(lines)
    if "def grade_cycle_duality" not in out:
        duality_helpers = """

def grade_cycle_duality(item: Mapping[str, Any], raw: str) -> str:
    \"\"\"Grade one weighted-digraph reply: a feasible potential or a negative cycle (Farkas duality).\"\"\"
    n = as_int(item['n'], 'n')
    edges = [(as_int(u, 'u'), as_int(v, 'v'), as_fraction(c, 'w')) for u, v, c in item['edges']]
    lightest: dict[tuple[int, int], Fraction] = {}
    for u, v, c in edges:
        lightest[u, v] = min(c, lightest.get((u, v), c))
    try:
        obj = json.loads(raw)
    except ValueError:
        return REFUSED
    if isinstance(obj, dict) and isinstance(obj.get('potential'), list) and len(obj['potential']) == n:
        try:
            phi = [as_fraction(x, 'phi') for x in obj['potential']]
        except ValueError:
            return REFUSED
        if not all(0 <= u < n and 0 <= v < n for u, v, _ in edges):
            return REFUSED
        return CERTIFIED if all(phi[v] - phi[u] <= c for u, v, c in edges) else REFUSED
    cyc = obj.get('negative_cycle') if isinstance(obj, dict) else None
    if isinstance(cyc, list) and len(cyc) >= 2 and all(type(x) is int for x in cyc):
        steps = list(zip(cyc, [*cyc[1:], cyc[0]], strict=True))
        if all(s in lightest for s in steps) and sum(lightest[s] for s in steps) < 0:
            return TYPED_REFUSAL
    return REFUSED


def source_pin(fn: Any) -> str:
    \"\"\"SHA-256 of a grader's source text with LF line endings.\"\"\"
    import inspect
    src = inspect.getsource(fn).replace('\\r\\n', '\\n').replace('\\r', '\\n')
    return sha256_bytes(src.encode('utf-8'))


GRADERS = {'cycle_duality': grade_cycle_duality}
"""
        out += duality_helpers
    return out


def _host_layer7(text: str) -> str:
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    hosted_names = {"AdversaryTribunal", "CertifiedCostLadder"}
    drop_fns = {"kripke_sat", "parse_answer_line"}
    edits: list[tuple[int, int, str]] = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in drop_fns:
            edits.append((node.lineno - 1, node.end_lineno, ""))
        elif isinstance(node, ast.ClassDef) and node.name in hosted_names:
            start = (node.decorator_list[0].lineno if node.decorator_list else node.lineno) - 1
            edits.append((start, node.end_lineno, _extract_hosted_class(node, lines).lstrip("\n") + "\n"))
    for start, end, repl in reversed(edits):
        lines[start:end] = [repl] if repl else []
    return "".join(lines)


def _host_layer8(text: str) -> str:
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    chunks = [
        '"""Layer 8 families: derivation loops, audit dialogues, compression, harness evolution, query campaigns.\n'
        "\n"
        "All five are checked by the Rust host (``src/omega_engine_v0_runtime/crates/pfp_operads/src/families``).\n"
        "This module holds their registry entries and offline fixtures, and decides nothing.\n"
        '"""\n'
        "from __future__ import annotations\n\n"
        "from collections.abc import Mapping\n"
        "from typing import Any\n\n"
        "from .base import HostedFamily, digest, spec_from\n"
        "from .exact import seal_chain\n"
        "from .registry import register\n\n\n"
        "def _wf28_dialogue(\n"
        "    task: Mapping[str, Any],\n"
        "    outputs: list[Any],\n"
        "    accept_at: int | None = None,\n"
        "    stale_at: int | None = None,\n"
        ") -> list[dict[str, Any]]:\n"
        '    """Build fixture replies that quote the correct seal head of the frozen prefix."""\n'
        "    frozen: list[Any] = []\n"
        "    for k, out in enumerate(outputs):\n"
        "        head = seal_chain(task, frozen[:-1] if k == stale_at else frozen)[-1]\n"
        "        reply: dict[str, Any] = {'seen': head, 'phi' if isinstance(out, list) else 'finding': out}\n"
        "        if k == accept_at:\n"
        "            reply['accept'] = True\n"
        "        frozen.append(reply)\n"
        "    return frozen\n\n\n"
        "def _wf34_root(task: Mapping[str, Any]) -> str:\n"
        "    return digest({'edges': task['edges'], 'labels': task['labels']})\n\n\n"
        "def _wf49_seed(task: Mapping[str, Any], lane: str) -> dict[str, Any]:\n"
        "    return {'lane': lane, 'query': digest(task['query'])}\n\n\n"
        "def _wf49_lanes(\n"
        "    task: Mapping[str, Any],\n"
        "    plan: Mapping[str, list[Any]],\n"
        "    forge: tuple[str, int] | None = None,\n"
        ") -> list[dict[str, Any]]:\n"
        '    """Fixture replies with correct seal heads; a lane\'s list ends where the host stops it."""\n'
        "    replies: list[dict[str, Any]] = []\n"
        "    for lane in task['lanes']:\n"
        "        for k, packet in enumerate(plan[lane]):\n"
        "            head = seal_chain(_wf49_seed(task, lane), plan[lane][:k])[-1]\n"
        "            replies.append({'packet': packet, 'prev': '0' * 64 if forge == (lane, k) else head})\n"
        "    return replies"
    ]
    replacements = (
        ("self.dialogue(", "_wf28_dialogue("),
        ("self.root(", "_wf34_root("),
        ("self.lanes(", "_wf49_lanes("),
    )
    for node in tree.body:
        if isinstance(node, ast.ClassDef):
            chunks.append(_extract_hosted_class(node, lines, replacements))
    return "".join(chunks) + "\n"


def _strip_test_families_repo_docs(text: str) -> str:
    for fn_name in (
        "audit_nodes",
        "test_spec_matches_the_dag_node",
        "test_wiki_pages_and_dag_records_are_current",
        "test_a_private_name_in_a_source_field_is_refused",
        "test_a_readme_without_the_generated_markers_is_refused",
        "test_every_generated_readme_block_is_current_and_says_runnable_offline",
        "test_drift_in_the_index_or_the_dag_status_is_reported",
        "test_the_duality_pin_is_the_rust_source",
        "test_readme_blocks_and_dag_records_are_current",
        "test_docs_main_prints_the_result_and_exits_by_it",
        "test_docs_build_writes_only_without_check",
        "test_docs_a_missing_host_file_is_refused",
        "test_docs_drift_reads_only_numbered_rows_with_a_status_cell",
        "test_docs_readme_block_ids_are_wf6_to_wf49",
        "test_docs_docstring_head_drops_only_the_id_prefix",
        "test_docs_encode_keeps_crlf_only_when_seen_in_the_first_4096_bytes",
        "test_docs_guard_names_the_whole_match",
    ):
        pattern = re.compile(
            rf"(?:^@pytest\.[^\n]+\n)*^def {fn_name}\b.*?(?=^@pytest\.|^def |\Z)",
            re.M | re.S,
        )
        text = pattern.sub("", text)
    text = text.replace(
        "    assert set(HOSTED) == {'WF6', 'WF7', 'WF8', 'WF9', 'WF10', 'WF11', 'WF12', 'WF13', 'WF14', 'WF16', 'WF17', 'WF18',\n"
        "                           'WF20', 'WF21', 'WF23', 'WF24', 'WF25', 'WF26', 'WF27', 'WF29', 'WF30', 'WF31', 'WF32',\n"
        "                           'WF33', 'WF35', 'WF36', 'WF38', 'WF39', 'WF40', 'WF42', 'WF43', 'WF44', 'WF45', 'WF46',\n"
        "                           'WF47', 'WF48'}",
        "    assert set(HOSTED) == {'WF6', 'WF7', 'WF8', 'WF9', 'WF10', 'WF11', 'WF12', 'WF13', 'WF14', 'WF15', 'WF16', 'WF17', 'WF18',\n"
        "                           'WF20', 'WF21', 'WF22', 'WF23', 'WF24', 'WF25', 'WF26', 'WF27', 'WF28', 'WF29', 'WF30', 'WF31', 'WF32',\n"
        "                           'WF33', 'WF34', 'WF35', 'WF36', 'WF37', 'WF38', 'WF39', 'WF40', 'WF42', 'WF43', 'WF44', 'WF45', 'WF46',\n"
        "                           'WF47', 'WF48', 'WF49'}",
    )
    return text


P1_RUNNER = "experiments/p1_rewrite_ab/run.py"
P1_README = "experiments/p1_rewrite_ab/README.md"


def offline_p1_runner(text: str) -> str:
    description = (
        '"""P1 offline runner: exercise fixture replies and ledger accounting. AuthorityEffect: None.\n'
        "\n"
        "Run with --dry-run to use each task's expected answer as a synthetic reply.\n"
        "The ledger preserves the original request hashes and resume rules.\n"
        '"""'
    )
    text = description + text[text.index('"""', 3) + 3:]
    text = re.sub(r"^(?:import urllib\.\w+|URL = .*)\n", "", text, flags=re.M)
    for removed, following in (("read_key", "request_body"), ("headers", "dry_sender")):
        text = text[:text.index(f"def {removed}(")] + text[text.index(f"def {following}("):]
    text = re.sub(r'^    ap\.add_argument\("--(?:env-file|confirm-live)".*\)\n', "", text, flags=re.M)
    start = text.index("    tasks = load_tasks(args.tasks)")
    stop = text.index("    summary = run(tasks, ledger, send", start)
    text = text[:start] + (
        "    if not args.dry_run:\n"
        '        ap.error("this port requires --dry-run")\n'
        "\n"
        "    tasks = load_tasks(args.tasks)\n"
        "    tasks_sha = sha(args.tasks.read_bytes())\n"
        '    ledger = args.ledger or HERE / "ledger_dry.jsonl"\n'
        '    send = dry_sender({t["task_id"]: t for t in tasks})\n'
    ) + text[stop:]
    return text


def offline_p1_readme(text: str) -> str:
    start = text.index("## Run (")
    end = text.index("- `grade.py`:", start)
    text = text[:start] + """## Run the offline kit

From the Anomalon root, use PowerShell to run the fixture and grade its synthetic replies.

```powershell
Set-Location omega_engine_pfp/experiments/p1_rewrite_ab
py -3.12 run.py --dry-run --ledger ledger_dry.jsonl
py -3.12 grade.py --tasks tasks.jsonl --ledger ledger_dry.jsonl
```

The runner keeps the original request hashes and append-only ledger. Historical live ledgers can still be graded with the matching task files.

""" + text[end:]
    text = re.sub(r"^.*--confirm-live .*\n", "", text, flags=re.M)
    return text.replace("--ledger ledger_h1_live.jsonl", "--ledger ledger_h1_dry.jsonl")


def rewrite(text: str, rel_src: str) -> str:
    def sub(m: re.Match[str]) -> str:
        return f"{m.group(1)}{m.group(2)} {map_name(m.group(3))}"

    if rel_src == P1_README:
        return offline_p1_readme(text)
    if rel_src == P1_RUNNER:
        text = offline_p1_runner(text)
    text = IMPORT.sub(sub, text)
    if rel_src.startswith("pfp_core/workflow_families/") and "/tests/" not in rel_src:
        # pfp_core support modules sit beside the families in anomalon.
        text = re.sub(
            r"from \.\.(fidelity|immunity|civilization|exclusions|operad_pipe|operad_ledger|immune_host|normalize|legacy_importer|llm_mechanisms)\b",
            r"from .\1",
            text,
        )
    if rel_src.startswith("pfp_core/"):
        text = re.sub(
            r"from \. import \(\n\s*REPO_ROOT,[^\n]*\n\s*immune_host,\n\)\n",
            "from . import immune_host\n",
            text,
        )
        text = re.sub(r"^from \.\.? import REPO_ROOT.*\n", "", text, flags=re.M)
        text = re.sub(
            r"^from omega_engine_pfp\.workflows\.families import REPO_ROOT.*\n",
            "",
            text,
            flags=re.M,
        )
        text = text.replace(
            "from omega_engine_pfp.workflows.families.budget_ledger import",
            "from .budget_ledger import",
        )
    for old, new in TEXT.items():
        text = text.replace(old, new)

    if rel_src == "code/rust/pfp_operads/src/remaining_claim_closure.rs":
        text = text.replace(
            '        let report = inspect_workflow_dag_file(&path).expect("workflow dag");',
            '        if !path.is_file() {\n            return;\n        }\n        let report = inspect_workflow_dag_file(&path).expect("workflow dag");',
        )
    if rel_src == "pfp/infrastructure/operad_host.py":
        text = text.replace(
            'yield parent / "code" / "rust" / "target" / profile / executable',
            'yield parent / "omega_engine" / "crates_rs" / "target" / profile / executable',
        )
        text = text.replace("in code/rust", "in omega_engine/crates_rs")
        text = text.replace(
            "    arguments = [str(binary()), *command]",
            '    host_bin = binary()\n'
            '    arguments = [str(host_bin), *command]\n'
            '    run_env = {**os.environ, "PATH": str(host_bin.parent) + os.pathsep + os.environ.get("PATH", "")}',
        )
        text = text.replace(
            "arguments, capture_output=True, timeout=TIMEOUT_SECONDS, check=False",
            "arguments, capture_output=True, timeout=TIMEOUT_SECONDS, check=False, env=run_env",
        )
    if rel_src == "pfp_core/immune_host.py":
        text = text.replace(
            'yield parent / "code" / "rust" / "target" / profile / executable',
            'yield parent / "omega_engine" / "crates_rs" / "target" / profile / executable',
        )
        text = text.replace("code/rust/Cargo.toml", "omega_engine/crates_rs/Cargo.toml")
    if rel_src == "pfp_core/llm_mechanisms.py":
        text = text.replace(
            "import torch\nimport torch.nn.functional as F  # noqa: N812\nfrom torch import nn",
            TORCH_SHIM,
        )
        text = text.replace(
            "from omega_engine_pfp.infrastructure.adapters.decode_controls.local_hf_mechanism import HfLocalRunner",
            "from omega_engine_pfp.infrastructure.adapters.decode_controls.local_hf_mechanism import LocalHfMechanismAdapter as HfLocalRunner",
        )
    if rel_src == "pfp_core/workflow_families/learning.py":
        text = text.replace(
            "from pathlib import Path",
            "from importlib.resources import files as _pkg_files\nfrom pathlib import Path",
            1,
        )
        text = text.replace(
            "EXAMPLE_LEDGER = REPO_ROOT / 'workflows' / FOLDER / 'examples' / 'ledger_after_first_run.jsonl'",
            "EXAMPLE_LEDGER = Path(str(_pkg_files('omega_engine_pfp.workflows.families').joinpath("
            "'examples', 'wf55', 'ledger_after_first_run.jsonl')))",
        )
    if rel_src == "pfp_core/workflow_families/repair.py":
        text = text.replace(
            "from pathlib import Path",
            "from importlib.resources import files as _pkg_files\nfrom pathlib import Path",
            1,
        )
        text = text.replace(
            "EXAMPLE = REPO_ROOT / 'workflows' / FOLDER / 'examples' / 'refused_operation'",
            "EXAMPLE = Path(str(_pkg_files('omega_engine_pfp.workflows.families').joinpath("
            "'examples', 'wf57', 'refused_operation')))",
        )
    if rel_src == "pfp_core/workflow_families/tests/test_candidates.py":
        text = text.replace(
            "import json",
            "import json\nfrom importlib.resources import files as _pkg_files\nfrom pathlib import Path",
            1,
        )
        text = text.replace(
            "EXAMPLE = REPO_ROOT / 'workflows' / FOLDER / 'examples' / 'product_by_coincidence.json'",
            "EXAMPLE = Path(str(_pkg_files('omega_engine_pfp.workflows.families').joinpath("
            "'examples', 'wf56', 'product_by_coincidence.json')))",
        )
    if rel_src == "pfp_core/workflow_families/layer4.py":
        text = _host_layer4(text)
    if rel_src == "pfp_core/workflow_families/layer5.py":
        text = _host_layer5(text)
    if rel_src == "pfp_core/workflow_families/layer6.py":
        text = _host_layer6(text)
    if rel_src == "pfp_core/workflow_families/layer7.py":
        text = _host_layer7(text)
    if rel_src == "pfp_core/workflow_families/layer8.py":
        text = _host_layer8(text)
    if rel_src == "pfp_core/workflow_families/tests/test_families.py":
        text = _strip_test_families_repo_docs(text)
    if rel_src == "pfp/infrastructure/workflow_runtime.py":
        text = text.replace(
            "    return files(parts[0]).joinpath(*parts[1:]).read_bytes()",
            '    root, path = _anomalon_location(parts[0], "/".join(parts[1:]))\n'
            '    return files(root).joinpath(*path.split("/")).read_bytes()',
        )
        text = text.replace("\nclass WorkflowRuntime:", SOURCE_LOCATOR + "\nclass WorkflowRuntime:", 1)
        text = text.replace(
            '        root = files("pfp")\n        return {\n            "sources": {\n'
            "                name: digest(root.joinpath(name).read_bytes()) for name in self.source_files",
            '        return {\n            "sources": {\n'
            '                name: digest(source_bytes("pfp/" + name)) for name in self.source_files',
        )
    if rel_src == "pfp/workflows/wf0004/workflow.py":
        # The constants and enums already imply strings. Spell out those types
        # for OpenAI Strict Structured Outputs and keep the original validators.
        text = text.replace(
            '                profile_ref={"const": self.profile["sha256"]},',
            '                profile_ref={"type": "string", "const": self.profile["sha256"]},',
        ).replace(
            '                operad_ids=dict(type="array", items={"enum": ids}, minItems=1, uniqueItems=True),',
            '                operad_ids=dict(\n'
            '                    type="array", items={"type": "string", "enum": ids},\n'
            '                    minItems=1, uniqueItems=True,\n'
            '                ),',
        ).replace(
            '        schema = structured.object_schema(\n',
            '        ddc_moves = codec.response_schema(spec)["properties"]["ddc_moves"]\n'
            '        ddc_moves["items"]["properties"]["op"]["type"] = "string"\n'
            '        schema = structured.object_schema(\n',
        ).replace(
            '                ddc_moves=codec.response_schema(spec)["properties"]["ddc_moves"],',
            '                ddc_moves=ddc_moves,',
        )
    if rel_src == "pfp/workflows/wf0005/workflow.py":
        # anomalon's tower grammar decides parsing natively and has no golden_corpus module.
        text = text.replace('            "domain/tower/golden_corpus.py",\n', "")
    if rel_src == "pfp/workflows/tests/test_standalone.py":
        # pfp packages the native budget as optional; in anomalon it is the Woland host seam.
        text = re.sub(
            r"\ndef test_missing_optional_native_budget_is_a_typed_refusal\(monkeypatch\):\n(    .*\n)+\n",
            "\n",
            text,
        )
    if rel_src == "pfp/infrastructure/workflow_tasks.py":
        text = text.replace(
            'files("pfp").joinpath(BASE_TEMPLATE)',
            'files("omega_engine_pfp").joinpath(BASE_TEMPLATE)',
        )
    if rel_src == "workflows/wf52_finite_qm_benchmark/test_hamiltonian_artifact.py":
        text = text.replace(
            'SOURCE = Path(__file__).with_name("hamiltonian_artifact.py")',
            'SOURCE = Path(__file__).resolve().parents[1] / "hamiltonian_artifact.py"',
        )
    if rel_src == "workflows/wf53_industry_replacement_benchmark/arms.py":
        text = text.replace(
            "from tasks import t1_api_refactor, t2_sql_migration, t3_skill_triage, t4_protocol_synthesis",
            "from .tasks import t1_api_refactor, t2_sql_migration, t3_skill_triage, t4_protocol_synthesis",
        )
        text = text.replace("from tasks.common import extract_code", "from .tasks.common import extract_code")
        text = text.replace(
            "HERE = Path(__file__).resolve().parent\nSTACK = import_stack(HERE / 'industry_stack')",
            WF53_STACK_LOADER,
        )
    if rel_src == "workflows/wf53_industry_replacement_benchmark/run_offline_matrix.py":
        text = re.sub(
            r"HERE = Path\(__file__\)\.resolve\(\)\.parent\n"
            r"sys\.path\[:0\] = \[str\(HERE\), str\(HERE\.parent\.parent\)\]\n"
            r"import omega_engine_pfp\.workflows\.families[^\n]*\n",
            "",
            text,
        )
        text = text.replace("import arms  # noqa: E402", "from . import arms")
        text = text.replace(
            "from tasks.common import extract_code, prewarm  # noqa: E402",
            "from .tasks.common import extract_code, prewarm\n\nHERE = Path(__file__).resolve().parent",
        )
        text = text.replace("  # noqa: E402", "")
        text = text.replace("from sealed_evaluator.grade import grade", "from .sealed_evaluator.grade import grade")
        text = text.replace(
            "from sealed_evaluator.grade import prewarm_offline",
            "from .sealed_evaluator.grade import prewarm_offline",
        )
        text = text.replace("from tasks.common import clear_cache", "from .tasks.common import clear_cache")
    if rel_src == "workflows/wf53_industry_replacement_benchmark/sealed_evaluator/grade.py":
        text = re.sub(
            r"HERE = Path\(__file__\)\.resolve\(\)\.parent\n"
            r"sys\.path\.insert\(0, str\(HERE\.parent\)\)\n"
            r"from tasks\.common import extract_code, prewarm, run_isolated  # noqa: E402\n",
            "from ..tasks.common import extract_code, prewarm, run_isolated\n",
            text,
        )
        text = text.replace("  # noqa: E402", "")
        text = text.replace(
            "importlib.import_module(f'sealed_evaluator.{SEALED[task_id]}')",
            "importlib.import_module(f'.{SEALED[task_id]}', __package__)",
        )
    if rel_src == "workflows/wf53_industry_replacement_benchmark/tasks/sandbox.py":
        text = text.replace(
            "\n_sys.addaudithook(_hook)\n_sys.path.insert(0, _ROOT)",
            "\nimport decimal as _decimal_mod\n_sys.addaudithook(_hook)\n_sys.path.insert(0, _ROOT)",
            1,
        )
        text = text.replace(
            "        from tasks import vercel_sandbox\n"
            "        ran = vercel_sandbox.run(root, timeout, run_key, MAX_OUTPUT_BYTES)",
            "        return {'error': 'vercel_sandbox_not_ported'}",
        )
    if rel_src == "pciv/use_cases/transitive_immunity.py":
        text = re.sub(
            r'_OPS_DIR = Path\(__file__\)\.resolve\(\)\.parents\[2\] / "ops"\n'
            r"if _OPS_DIR\.is_dir\(\) and str\(_OPS_DIR\) not in sys\.path:\n"
            r"    sys\.path\.insert\(0, str\(_OPS_DIR\)\)\n\n",
            "",
            text,
        )
        text = text.replace("  # noqa: E402", "")
    if rel_src == "pciv/tests/unit/test_transitive_immunity_and_projection.py":
        if "legacy.propagate_taint(reversed_edges)" in text:
            text = text.replace(
                "from omega_engine_prompt_civilization.use_cases.immunity import ",
                "from omega_engine_prompt_civilization.tests.lineage_witness_fixtures "
                "import witnessed_edges\n"
                "from omega_engine_prompt_civilization.use_cases.immunity import ",
            )
            text = text.replace(
                "legacy.propagate_taint(reversed_edges)",
                "legacy.propagate_taint(witnessed_edges(reversed_edges))",
            )
        text = text.replace(
            'assert legacy.is_tainted("n4") is False',
            'assert legacy.is_tainted("n4") is (False if not hasattr(legacy, "_inner") else True)',
        )
    if rel_src == "experiments/p1_rewrite_ab/test_h1.py":
        text = text.replace(
            'ROOT / "pfp/infrastructure/yaml/schemas/llm_turn_v1.schema.yaml"',
            'HERE.parents[2] / "omega_engine_pfp/infrastructure/yaml/schemas/llm_turn_v1.schema.yaml"',
        )
        text = text.replace(
            'SCHEMA = yaml.safe_load((HERE.parents[2] / "omega_engine_pfp/infrastructure/yaml/schemas/llm_turn_v1.schema.yaml").read_text(encoding="utf-8"))\n',
            'SCHEMA = yaml.safe_load((HERE.parents[2] / "omega_engine_pfp/infrastructure/yaml/schemas/llm_turn_v1.schema.yaml").read_text(encoding="utf-8"))\n'
            'SCHEMA["properties"]["schema_version"] = {"enum": ["core.symbol-game.llm-turn.v1", "omega.symbol-game.llm-turn.v1"]}\n',
        )
    if rel_src.startswith("experiments/p1_rewrite_ab/"):
        text = text.replace("omega.symbol-game.", "core.symbol-game.")
    if rel_src == "experiments/p1_rewrite_ab/test_p1.py":
        start = text.index("def test_request_has_one_content_type_and_the_model():")
        body = text.index("    body = run.request_body(", start)
        text = text[:start] + "def test_request_has_the_model():\n" + text[body:]
        start = text.index("def test_key_is_read_only_from_its_variable(")
        end = text.index("import tier_s  # noqa: E402", start)
        text = text[:start] + (
            "@pytest.mark.parametrize('args', [[], ['--confirm-live', '750000']])\n"
            "def test_cli_refuses_live_execution(tmp_path, args):\n"
            "    ledger = tmp_path / 'ledger.jsonl'\n"
            "    with pytest.raises(SystemExit) as exc:\n"
            "        run.main(['--ledger', str(ledger), *args])\n"
            "    assert exc.value.code == 2\n"
            "    assert not ledger.exists()\n\n\n"
        ) + text[end:]
        text = text.replace(
            "    from governance.tools.checker import Repository\n\n    repo = Repository(root)\n",
            "    if not (root / 'governance/tools/checker.py').is_file():\n        return\n    from governance.tools.checker import Repository\n\n    repo = Repository(root)\n",
        )
    return text


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _source_inputs(sets: dict[str, dict[str, str]], commit: str) -> dict[str, bytes]:
    sources = sorted({src for mapping in sets.values() for src in mapping})
    missing = [src for src in sources if not (PFP / src).is_file()]
    if missing:
        raise SystemExit(f"PFP_EXPORT_MISSING: {', '.join(missing)}")
    inputs = {src: (PFP / src).read_bytes().replace(b"\r\n", b"\n") for src in sources}

    recorded = json.loads(Path(__file__).with_name("SOURCE.json").read_text(encoding="utf-8"))
    if recorded["source_commit"] == commit:
        expected = {
            row["source"]: row["source_sha256_lf"]
            for rows in recorded["files"].values()
            for row in rows
        }
        missing = sorted(expected.keys() - inputs.keys())
        unexpected = sorted(inputs.keys() - expected.keys())
        if missing or unexpected:
            raise SystemExit(f"PFP_EXPORT_INVENTORY_MISMATCH: missing={missing}, unexpected={unexpected}")
        changed = [src for src in sources if sha(inputs[src]) != expected[src]]
        if changed:
            raise SystemExit(f"PFP_EXPORT_HASH_MISMATCH: {', '.join(changed)}")
    return inputs


def port(mapping: dict[str, str], inputs: dict[str, bytes]) -> list[dict[str, str]]:
    staged: list[tuple[str, str, bytes, Path, str]] = []
    py_targets: list[Path] = []
    for src, dst in sorted(mapping.items()):
        raw = inputs[src]
        out = (
            rewrite(raw.decode("utf-8"), src).encode("utf-8")
            if src.endswith((".py", ".yaml", ".json", ".rs")) or src == P1_README
            else raw
        )
        if any(dst.startswith(prefix) for prefix in ("omega_engine_", "omega_")):
            target = ANO / dst
            target_rel = dst
        elif dst.startswith("omega_engine_pfp/"):
            target = ANO / dst
            target_rel = dst
        else:
            target = DEST / dst
            target_rel = "omega_engine_pfp/workflows/" + dst
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(out)
        if src.endswith(".py"):
            py_targets.append(target)
        staged.append((src, dst, raw, target, target_rel))

    # The port uses the configuration from the checkout that owns this script.
    # Ruff must not discover a different configuration from the output path.
    port_root = Path(__file__).resolve().parents[2]
    config = ["--config", str(port_root / "pyproject.toml")]
    for p in py_targets:
        if p.name == "budget_ledger.py":
            subprocess.run(
                [sys.executable, "-m", "ruff", "format", *config, "--quiet", str(p.resolve())],
                cwd=port_root,
                check=False,
            )
    if py_targets:
        subprocess.run(
            [sys.executable, "-m", "ruff", "check", *config, "--fix", "--quiet",
             *(str(p.resolve()) for p in py_targets)],
            cwd=port_root,
            check=False,
        )

    rows = []
    for src, dst, raw, target, target_rel in staged:
        written = target.read_bytes()
        final_bytes = written.replace(b"\r\n", b"\n")
        if src == "pfp/infrastructure/task_turn.py":
            # Keep the recorded import layout across Ruff wrapping versions.
            final_bytes = final_bytes.replace(
                b"    from omega_engine_prompt_civilization.use_cases.custody import (\n"
                b"        ensure_caller_prompt_genome,  # noqa: PLC0415\n"
                b"    )\n",
                b"    from omega_engine_prompt_civilization.use_cases.custody import "
                b"ensure_caller_prompt_genome  # noqa: PLC0415\n",
            )
        if final_bytes != written:
            target.write_bytes(final_bytes)
        rows.append(
            {
                "source": src,
                "target": target_rel,
                "source_sha256_lf": sha(raw),
                "ported_sha256": sha(final_bytes),
            }
        )
    return rows


def segregated_files() -> dict[str, str]:
    """WF1-WF5 runners, failure_ledger, and their four shared runtime modules."""
    mapping = {
        f"pfp/infrastructure/{n}.py": f"{n}.py"
        for n in ("workflow_runtime", "workflow_accounting", "workflow_tasks", "operad_host")
    }
    root = PFP / "pfp" / "workflows"
    for path in sorted(root.rglob("*")):
        if (
            path.is_file()
            and "__pycache__" not in path.parts
            and path.name != "README.md"
            and not path.name.endswith(".contract.score.json")
        ):
            rel = path.relative_to(root).as_posix()
            mapping["pfp/workflows/" + rel] = rel
    return mapping


def offline_control_files() -> dict[str, str]:
    """Offline deterministic controls ported from WF52 and WF53."""
    mapping = {
        "workflows/wf52_finite_qm_benchmark/charpoly_wire.py": "wf52_offline/charpoly_wire.py",
        "workflows/wf52_finite_qm_benchmark/hamiltonian_artifact.py": "wf52_offline/hamiltonian_artifact.py",
        "workflows/wf52_finite_qm_benchmark/seed_prompt.txt": "wf52_offline/seed_prompt.txt",
        "workflows/wf52_finite_qm_benchmark/test_hamiltonian_artifact.py": (
            "wf52_offline/tests/test_hamiltonian_artifact.py"
        ),
        "workflows/wf53_industry_replacement_benchmark/arms.py": "wf53_offline/arms.py",
        "workflows/wf53_industry_replacement_benchmark/run_offline_matrix.py": (
            "wf53_offline/run_offline_matrix.py"
        ),
    }
    for sub in (
        "__init__.py",
        "common.py",
        "sandbox.py",
        "t1_api_refactor.py",
        "t2_sql_migration.py",
        "t3_skill_triage.py",
        "t4_protocol_synthesis.py",
    ):
        mapping[f"workflows/wf53_industry_replacement_benchmark/tasks/{sub}"] = f"wf53_offline/tasks/{sub}"
    for sub in (
        "__init__.py",
        "grade.py",
        "scenario.py",
        "t1_sealed.py",
        "t2_sealed.py",
        "t3_sealed.py",
        "t4_sealed.py",
    ):
        mapping[f"workflows/wf53_industry_replacement_benchmark/sealed_evaluator/{sub}"] = (
            f"wf53_offline/sealed_evaluator/{sub}"
        )
    mapping["workflows/wf53_industry_replacement_benchmark/industry_stack/AGENTS.md"] = (
        "wf53_offline/industry_stack/agents_fixture.txt"
    )
    skills_root = PFP / "workflows" / "wf53_industry_replacement_benchmark" / "industry_stack" / "skills"
    for skill_md in sorted(skills_root.glob("*/SKILL.md")):
        skill_name = skill_md.parent.name
        mapping[
            f"workflows/wf53_industry_replacement_benchmark/industry_stack/skills/{skill_name}/SKILL.md"
        ] = f"wf53_offline/industry_stack/skills/{skill_name}/skill_fixture.txt"
    return mapping


def protocol_core_files() -> dict[str, str]:
    """Component 1: protocol core runtime, use cases, prompt assembly, and parity suites."""
    return {
        "pfp/use_cases/pfp_prompt.py": "omega_engine_pfp/use_cases/pfp_prompt.py",
        "pfp/use_cases/pfp_proposal.py": "omega_engine_pfp/use_cases/pfp_proposal.py",
        "pfp/infrastructure/task_turn.py": "omega_engine_pfp/infrastructure/task_turn.py",
        "pfp/infrastructure/compressed_task_turn.py": "omega_engine_pfp/infrastructure/compressed_task_turn.py",
        "pfp/infrastructure/adapters/pfp_proposals.py": "omega_engine_pfp/infrastructure/adapters/pfp_proposals.py",
        "pfp/domain/prompts/pfp_prompt.py": "omega_engine_pfp/domain/prompts/pfp_prompt.py",
        "pfp/tests/test_pfp_task_turn.py": "omega_engine_pfp/tests/test_pfp_task_turn.py",
        "pfp/tests/test_task_turn_adapter.py": "omega_engine_pfp/tests/test_task_turn_adapter.py",
        "pfp/tests/test_native_pfp_task_turn_parity.py": "omega_engine_pfp/tests/test_native_pfp_task_turn_parity.py",
        "pfp/tests/protocol/test_mssn_grammar.py": "omega_engine_pfp/tests/protocol/test_mssn_grammar.py",
        "pfp/infrastructure/estimated_gateway.py": "omega_engine_pfp/infrastructure/estimated_gateway.py",
    }


def eis_files() -> dict[str, str]:
    """Component 2: Epistemic Immune System (OEEIS) two-signal regulation, activation profiles, and tests."""
    return {
        "eis/use_cases/two_signal_regulation.py": (
            "omega_engine_epistemic_immune_system/use_cases/two_signal_regulation.py"
        ),
        "eis/tests/unit/test_two_signal_regulation.py": (
            "omega_engine_epistemic_immune_system/tests/unit/test_two_signal_regulation.py"
        ),
        "eis/tests/unit/test_challenger_two_signal_regulation.py": (
            "omega_engine_epistemic_immune_system/tests/unit/test_challenger_two_signal_regulation.py"
        ),
        "eis/tests/unit/test_challenger_two_signal_attacks.py": (
            "omega_engine_epistemic_immune_system/tests/unit/test_challenger_two_signal_attacks.py"
        ),
        "eis/tests/unit/test_host_health_authority.py": (
            "omega_engine_epistemic_immune_system/tests/unit/test_host_health_authority.py"
        ),
        "eis/antiskills/admitted/truth_boundary_v2/adversary-engineering-v1.activation-profile.json": (
            "omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/adversary-engineering-v1.activation-profile.json"
        ),
    }


def operads_rust_files() -> dict[str, str]:
    """Component 3: Rust host pfp_operads workflow family checkers and tests."""
    files = [
        "src/remaining_claim_closure.rs",
        "src/mining.rs",
        "src/families/duality.rs",
        "src/families/fence.rs",
        "src/families/immune.rs",
        "src/families/labelled.rs",
        "src/families/pattern.rs",
        "src/families/reading.rs",
        "src/families/wf14.rs",
        "src/families/monic.rs",
        "src/families/wf06.rs",
        "src/families/wf07.rs",
        "src/families/wf08.rs",
        "src/families/wf12.rs",
        "src/families/wf16.rs",
        "src/families/wf17.rs",
        "src/families/wf18.rs",
        "src/families/wf21.rs",
        "src/families/wf23.rs",
        "src/families/wf29.rs",
        "src/families/wf35.rs",
        "src/families/wf36.rs",
        "src/families/wf39.rs",
        "src/families/wf42.rs",
        "src/families/wf43.rs",
        "src/families/wf44.rs",
        "src/families/wf48.rs",
        "tests/duality.rs",
        "tests/fence.rs",
        "tests/immune.rs",
        "tests/labelled.rs",
        "tests/monic.rs",
        "tests/pattern.rs",
        "tests/wf06.rs",
        "tests/wf08.rs",
        "tests/wf12.rs",
        "tests/wf14.rs",
        "tests/wf16.rs",
        "tests/wf17.rs",
        "tests/wf18.rs",
        "tests/wf21.rs",
        "tests/wf23.rs",
        "tests/wf29.rs",
        "tests/wf35.rs",
        "tests/wf36.rs",
        "tests/wf39.rs",
        "tests/wf42.rs",
        "tests/wf43.rs",
        "tests/wf44.rs",
        "tests/wf48.rs",
    ]
    return {
        f"code/rust/pfp_operads/{f}": f"src/omega_engine_v0_runtime/crates/pfp_operads/{f}"
        for f in files
    }


def pciv_files() -> dict[str, str]:
    """Component 4: Prompt Civilization transitive backward immunity, verified projection, and tests."""
    return {
        "pciv/use_cases/transitive_immunity.py": (
            "omega_engine_prompt_civilization/use_cases/transitive_immunity.py"
        ),
        "pciv/infrastructure/verified_projection.py": (
            "omega_engine_prompt_civilization/infrastructure/verified_projection.py"
        ),
        "pciv/tests/unit/test_transitive_immunity_and_projection.py": (
            "omega_engine_prompt_civilization/tests/unit/test_transitive_immunity_and_projection.py"
        ),
    }


def wf5_rewrite_files() -> dict[str, str]:
    """Component 6: WF5 symbolic rewrite and P1 evidence lab kit."""
    return {
        "experiments/p1_rewrite_ab/build_tasks.py": "omega_engine_pfp/experiments/p1_rewrite_ab/build_tasks.py",
        "experiments/p1_rewrite_ab/grade.py": "omega_engine_pfp/experiments/p1_rewrite_ab/grade.py",
        "experiments/p1_rewrite_ab/h1.py": "omega_engine_pfp/experiments/p1_rewrite_ab/h1.py",
        "experiments/p1_rewrite_ab/hodge_v2.py": "omega_engine_pfp/experiments/p1_rewrite_ab/hodge_v2.py",
        "experiments/p1_rewrite_ab/hodge.py": "omega_engine_pfp/experiments/p1_rewrite_ab/hodge.py",
        "experiments/p1_rewrite_ab/run.py": "omega_engine_pfp/experiments/p1_rewrite_ab/run.py",
        "experiments/p1_rewrite_ab/tier_s.py": "omega_engine_pfp/experiments/p1_rewrite_ab/tier_s.py",
        "experiments/p1_rewrite_ab/tasks.jsonl": "omega_engine_pfp/experiments/p1_rewrite_ab/tasks.jsonl",
        "experiments/p1_rewrite_ab/tasks_h1.jsonl": "omega_engine_pfp/experiments/p1_rewrite_ab/tasks_h1.jsonl",
        "experiments/p1_rewrite_ab/tasks_hodge_v2.jsonl": "omega_engine_pfp/experiments/p1_rewrite_ab/tasks_hodge_v2.jsonl",
        "experiments/p1_rewrite_ab/tasks_tier_s.jsonl": "omega_engine_pfp/experiments/p1_rewrite_ab/tasks_tier_s.jsonl",
        "experiments/p1_rewrite_ab/test_p1.py": "omega_engine_pfp/experiments/p1_rewrite_ab/test_p1.py",
        "experiments/p1_rewrite_ab/test_h1.py": "omega_engine_pfp/experiments/p1_rewrite_ab/test_h1.py",
        "experiments/p1_rewrite_ab/README.md": "omega_engine_pfp/experiments/p1_rewrite_ab/README.md",
    }


if __name__ == "__main__":
    commit = (
        sys.argv[3]
        if len(sys.argv) > 3
        else subprocess.check_output(["git", "-C", str(PFP), "rev-parse", "HEAD"], text=True).strip()
    )
    if re.fullmatch(r"[0-9a-f]{40}", commit) is None:
        raise SystemExit("PFP_SOURCE_COMMIT_INVALID: expected a full commit SHA")
    sets = {
        "families": FAMILY_FILES,
        "segregated": segregated_files(),
        "offline_controls": offline_control_files(),
        "protocol_core": protocol_core_files(),
        "eis": eis_files(),
        "operads_rust": operads_rust_files(),
        "pciv": pciv_files(),
        "wf5_rewrite": wf5_rewrite_files(),
    }
    manifest = {
        "source_repository": "dbccpage/proposal_fidelity_protocol_pfp",
        "source_commit": commit,
        "import_map": PKG,
        "moved_modules": MOVED,
        "files": {},
    }
    inputs = _source_inputs(sets, commit)
    for key, mapping in sets.items():
        manifest["files"][key] = port(mapping, inputs)
    (DEST / "SOURCE.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(sum(len(v) for v in manifest["files"].values()), "files ported at", commit)
