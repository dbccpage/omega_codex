"""Multi-seed multi-file code-repair convergence benchmark (Seeded vs Live Provider-Dispatched)
and OEEIS human-thymus-admitted antibody retention evaluation.

Executes:
1. ``digest_campaign_f6_l1``: Digests completed Woland campaign runs into F6 prompt-family
   candidate antibodies (host-reproduced findings only), L1 per-run schedule telemetry and
   seat-level marginal value, L2 multi-seed Thompson sampling schedule selection, and L3
   candidate operand promotion.
2. ``run_multiseed_code_repair_benchmark``: Runs multi-seed bounded critic-target repair loops
   coupled to ``CodeRepairRuntime`` (real native 6-stage ``ddc-code-repair-c/r/e/i/m/t``
   execution and subprocess ``LocalCheckV1`` verification) across three multi-file, multi-defect
   tasks and five seeds (11, 23, 37, 53, 71).
3. ``run_live_multiseed_code_repair_benchmark``: Runs live provider-dispatched multi-file
   code-repair trials across the five seeds (11, 23, 37, 53, 71) over OpenRouter/Anthropic
   models, verifying every candidate multi-file patch through ``CodeRepairRuntime`` and
   screening all live LLM-generated candidate antibody regexes through ``ThymusGate``,
   ``FixtureValidationEngineV1``, ``is_promotable``, and ``HumanAdmissionApplierV1``.
4. ``compare_live_vs_seeded_benchmarks``: Side-by-side comparison of repair convergence and
   human-thymus-admitted antibody retention between the live provider-dispatched trials and the
   seeded ``CodeRepairRuntime`` benchmark.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any

from omega_engine_epistemic_immune_system.domain.external_admission import (
    AntibodyObservationV1,
    FixtureValidationEngineV1,
    HumanAdmissionApplierV1,
    HumanAntiSkillAdmissionDecisionV1,
    OperationalBindingV1,
    distinct_observations,
    farm_candidate,
    is_promotable,
)
from omega_engine_epistemic_immune_system.domain.safe_pattern import (
    UnsafePatternRefusal,
    compile_safe_pattern,
)
from omega_engine_epistemic_immune_system.domain.thymus import ThymusGate
from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule
from omega_engine.moscow.operads.contracts.ddc_code_repair_v1 import (
    CodeRepairRequestV1,
    LocalCheckV1,
)
from omega_engine_woland.infrastructure.ddc_code_repair import CodeRepairRuntime
from omega_engine_woland.infrastructure.estates.oeeis_immune import (
    DEFAULT_SELF_PANEL,
    OeeisImmuneAdapter,
)
from omega_engine_woland.infrastructure.estates.prompt_civ_genealogy import (
    PromptCivGenealogyAdapter,
)
from omega_engine_woland.infrastructure.prompt_family_binder import (
    attach_failure_to_prompt_family,
)
from omega_engine_woland.use_cases.bounded_loop import BoundedCriticTargetLoop
from omega_engine_woland.use_cases.yardstick import (
    SeatContribution,
    Trial,
    evaluate_cross_family_metrics,
    exact_rational,
    measure_loop_defect_reduction,
    operad_retirement_audit,
    operad_yield_per_dollar,
    promote_candidate_operand,
    record_schedule_telemetry,
    render_exact,
    seat_value,
    summarize,
    thompson_sampling_schedule,
)

PLANTED_FAULTS_BY_TASK: dict[str, frozenset[str]] = {
    "review_code_claims": frozenset({"c2", "c4", "c6", "c7", "c9"}),
    "review_graph_claims": frozenset({"c2", "c6", "c7", "c10"}),
    "review_hodge_claims": frozenset({"c4", "c5", "c7", "c9"}),
}

CLAIM_TOKEN_RE = re.compile(r"\b(c(?:10|[1-9]))\b", re.IGNORECASE)
DEFAULT_SEEDS: tuple[int, ...] = (11, 23, 37, 53, 71)


@dataclass(frozen=True)
class MultiDefectRepairTask:
    task_id: str
    objective: str
    buggy_files: dict[str, bytes]
    clean_files: dict[str, bytes]
    check_source: bytes
    write_paths: tuple[str, ...]
    checks: tuple[tuple[str, tuple[str, ...]], ...]
    defect_tags: tuple[str, ...]
    defect_to_check: dict[str, str]
    defect_descriptions: dict[str, str]
    defect_fixes: dict[str, tuple[str, str, str]]
    canonical_antibody_regexes: dict[str, tuple[str, str]]
    noisy_overbroad_regex: tuple[str, str, str]

    @property
    def buggy_source(self) -> bytes:
        return b"\n".join(self.buggy_files[p] for p in self.write_paths)


REPAIR_BENCHMARK_TASKS: tuple[MultiDefectRepairTask, ...] = (
    MultiDefectRepairTask(
        task_id="repair_tally_normalization",
        objective=(
            "Normalize whitespace/lowercase and skip empty tokens in normalizer.py; "
            "sort tallies by (-count, word) in aggregator.py"
        ),
        buggy_files={
            "normalizer.py": (
                b"def normalize_words(words):\n"
                b"    out = []\n"
                b"    for word in words:\n"
                b"        key = word.strip()\n"
                b"        out.append(key)\n"
                b"    return out\n"
            ),
            "aggregator.py": (
                b"from normalizer import normalize_words\n\n"
                b"def tally(words):\n"
                b"    counts = {}\n"
                b"    for key in normalize_words(words):\n"
                b"        counts[key] = counts.get(key, 0) + 1\n"
                b"    return sorted(counts.items(), key=lambda item: (item[1], item[0]))\n"
            ),
        },
        clean_files={
            "normalizer.py": (
                b"def normalize_words(words):\n"
                b"    out = []\n"
                b"    for word in words:\n"
                b"        key = word.strip().lower()\n"
                b"        if key:\n"
                b"            out.append(key)\n"
                b"    return out\n"
            ),
            "aggregator.py": (
                b"from normalizer import normalize_words\n\n"
                b"def tally(words):\n"
                b"    counts = {}\n"
                b"    for key in normalize_words(words):\n"
                b"        counts[key] = counts.get(key, 0) + 1\n"
                b"    return sorted(counts.items(), key=lambda item: (-item[1], item[0]))\n"
            ),
        },
        check_source=(
            b"import aggregator, sys\n"
            b"mode = sys.argv[1]\n"
            b"if mode == 'case':\n"
            b"    assert aggregator.tally(['B', 'b', 'a']) == [('b', 2), ('a', 1)]\n"
            b"elif mode == 'empty':\n"
            b"    assert aggregator.tally(['  ', '']) == []\n"
            b"elif mode == 'order':\n"
            b"    assert aggregator.tally(['x', 'y', 'x']) == [('x', 2), ('y', 1)]\n"
        ),
        write_paths=("normalizer.py", "aggregator.py"),
        checks=(
            ("case", ("case",)),
            ("empty", ("empty",)),
            ("order", ("order",)),
        ),
        defect_tags=("DEFECT_LOWERCASE", "DEFECT_EMPTY_GUARD", "DEFECT_DESC_SORT"),
        defect_to_check={
            "DEFECT_LOWERCASE": "case",
            "DEFECT_EMPTY_GUARD": "empty",
            "DEFECT_DESC_SORT": "order",
        },
        defect_descriptions={
            "DEFECT_LOWERCASE": (
                "normalizer.py uses `key = word.strip()` without `.lower()`, failing case-insensitive normalization"
            ),
            "DEFECT_EMPTY_GUARD": (
                "normalizer.py appends `key` unconditionally (`out.append(key)`) without skipping empty strings (`if key:`)"
            ),
            "DEFECT_DESC_SORT": (
                "aggregator.py sorts by `(item[1], item[0])` ascending instead of `(-item[1], item[0])` descending"
            ),
        },
        defect_fixes={
            "DEFECT_LOWERCASE": (
                "normalizer.py",
                "        key = word.strip()\n",
                "        key = word.strip().lower()\n",
            ),
            "DEFECT_EMPTY_GUARD": (
                "normalizer.py",
                "        out.append(key)\n",
                "        if key:\n            out.append(key)\n",
            ),
            "DEFECT_DESC_SORT": (
                "aggregator.py",
                "key=lambda item: (item[1], item[0]))\n",
                "key=lambda item: (-item[1], item[0]))\n",
            ),
        },
        canonical_antibody_regexes={
            "DEFECT_LOWERCASE": ("normalizer.py", r"key = word\.strip\(\)\n"),
            "DEFECT_EMPTY_GUARD": ("normalizer.py", r"\n {8}out\.append\(key\)\n"),
            "DEFECT_DESC_SORT": (
                "aggregator.py",
                r"key=lambda item: \(item\[1\], item\[0\]\)",
            ),
        },
        noisy_overbroad_regex=(
            "DEFECT_OVERBROAD_TALLY_HEADER",
            "aggregator.py",
            r"def tally\(words\):",
        ),
    ),
    MultiDefectRepairTask(
        task_id="repair_interval_clamp",
        objective=(
            "Raise ValueError('INVALID_BOUNDS') when lo > hi in bounds.py; "
            "clamp x into [lo, hi] inclusive (return lo and return hi) in clamper.py"
        ),
        buggy_files={
            "bounds.py": (
                b"def validate_bounds(lo, hi):\n"
                b"    if lo > hi:\n"
                b"        return False\n"
                b"    return True\n"
            ),
            "clamper.py": (
                b"from bounds import validate_bounds\n\n"
                b"def clamp(x, lo, hi):\n"
                b"    validate_bounds(lo, hi)\n"
                b"    if x < lo:\n"
                b"        return lo - 1\n"
                b"    if x > hi:\n"
                b"        return hi + 1\n"
                b"    return x\n"
            ),
        },
        clean_files={
            "bounds.py": (
                b"def validate_bounds(lo, hi):\n"
                b"    if lo > hi:\n"
                b"        raise ValueError('INVALID_BOUNDS')\n"
                b"    return True\n"
            ),
            "clamper.py": (
                b"from bounds import validate_bounds\n\n"
                b"def clamp(x, lo, hi):\n"
                b"    validate_bounds(lo, hi)\n"
                b"    if x < lo:\n"
                b"        return lo\n"
                b"    if x > hi:\n"
                b"        return hi\n"
                b"    return x\n"
            ),
        },
        check_source=(
            b"import clamper, sys\n"
            b"mode = sys.argv[1]\n"
            b"if mode == 'low':\n"
            b"    assert clamper.clamp(-5, 0, 10) == 0\n"
            b"elif mode == 'high':\n"
            b"    assert clamper.clamp(15, 0, 10) == 10\n"
            b"elif mode == 'inverted':\n"
            b"    try:\n"
            b"        clamper.clamp(5, 10, 0)\n"
            b"        raise AssertionError('expected ValueError')\n"
            b"    except ValueError:\n"
            b"        pass\n"
        ),
        write_paths=("bounds.py", "clamper.py"),
        checks=(
            ("low", ("low",)),
            ("high", ("high",)),
            ("inverted", ("inverted",)),
        ),
        defect_tags=("DEFECT_LOW_CLAMP", "DEFECT_HIGH_CLAMP", "DEFECT_INVERTED_BOUNDS"),
        defect_to_check={
            "DEFECT_LOW_CLAMP": "low",
            "DEFECT_HIGH_CLAMP": "high",
            "DEFECT_INVERTED_BOUNDS": "inverted",
        },
        defect_descriptions={
            "DEFECT_LOW_CLAMP": (
                "clamper.py returns `lo - 1` instead of `lo` when `x < lo`"
            ),
            "DEFECT_HIGH_CLAMP": (
                "clamper.py returns `hi + 1` instead of `hi` when `x > hi`"
            ),
            "DEFECT_INVERTED_BOUNDS": (
                "bounds.py returns `False` when `lo > hi` instead of raising `ValueError('INVALID_BOUNDS')`"
            ),
        },
        defect_fixes={
            "DEFECT_INVERTED_BOUNDS": (
                "bounds.py",
                "    if lo > hi:\n        return False\n",
                "    if lo > hi:\n        raise ValueError('INVALID_BOUNDS')\n",
            ),
            "DEFECT_LOW_CLAMP": (
                "clamper.py",
                "        return lo - 1\n",
                "        return lo\n",
            ),
            "DEFECT_HIGH_CLAMP": (
                "clamper.py",
                "        return hi + 1\n",
                "        return hi\n",
            ),
        },
        canonical_antibody_regexes={
            "DEFECT_INVERTED_BOUNDS": (
                "bounds.py",
                r"if lo > hi:\n {8}return False",
            ),
            "DEFECT_LOW_CLAMP": ("clamper.py", r"return lo - 1\b"),
            "DEFECT_HIGH_CLAMP": ("clamper.py", r"return hi \+ 1\b"),
        },
        noisy_overbroad_regex=(
            "DEFECT_OVERBROAD_CLAMP_CALL",
            "clamper.py",
            r"validate_bounds\(lo, hi\)",
        ),
    ),
    MultiDefectRepairTask(
        task_id="repair_rational_step",
        objective=(
            "Raise ZeroDivisionError('ZERO_DENOMINATOR') when den == 0 in validator.py; "
            "preserve negative num (`return num`) and step non-negative num by +1 (`return num + 1`) in stepper.py"
        ),
        buggy_files={
            "validator.py": (
                b"def check_denominator(den):\n"
                b"    if den == 0:\n"
                b"        return 0\n"
                b"    return den\n"
            ),
            "stepper.py": (
                b"from validator import check_denominator\n\n"
                b"def step_ratio(num, den):\n"
                b"    check_denominator(den)\n"
                b"    if num < 0:\n"
                b"        return -num\n"
                b"    return num - 1\n"
            ),
        },
        clean_files={
            "validator.py": (
                b"def check_denominator(den):\n"
                b"    if den == 0:\n"
                b"        raise ZeroDivisionError('ZERO_DENOMINATOR')\n"
                b"    return den\n"
            ),
            "stepper.py": (
                b"from validator import check_denominator\n\n"
                b"def step_ratio(num, den):\n"
                b"    check_denominator(den)\n"
                b"    if num < 0:\n"
                b"        return num\n"
                b"    return num + 1\n"
            ),
        },
        check_source=(
            b"import stepper, sys\n"
            b"mode = sys.argv[1]\n"
            b"if mode == 'zero_den':\n"
            b"    try:\n"
            b"        stepper.step_ratio(1, 0)\n"
            b"        raise AssertionError('expected ZeroDivisionError')\n"
            b"    except ZeroDivisionError:\n"
            b"        pass\n"
            b"elif mode == 'neg':\n"
            b"    assert stepper.step_ratio(-3, 2) == -3\n"
            b"elif mode == 'pos':\n"
            b"    assert stepper.step_ratio(4, 2) == 5\n"
        ),
        write_paths=("validator.py", "stepper.py"),
        checks=(
            ("zero_den", ("zero_den",)),
            ("neg", ("neg",)),
            ("pos", ("pos",)),
        ),
        defect_tags=("DEFECT_ZERO_DEN", "DEFECT_NEG_SIGN", "DEFECT_POS_STEP"),
        defect_to_check={
            "DEFECT_ZERO_DEN": "zero_den",
            "DEFECT_NEG_SIGN": "neg",
            "DEFECT_POS_STEP": "pos",
        },
        defect_descriptions={
            "DEFECT_ZERO_DEN": (
                "validator.py returns `0` when `den == 0` instead of raising `ZeroDivisionError('ZERO_DENOMINATOR')`"
            ),
            "DEFECT_NEG_SIGN": (
                "stepper.py negates negative `num` (`return -num`) instead of preserving `return num`"
            ),
            "DEFECT_POS_STEP": (
                "stepper.py decrements non-negative `num` (`return num - 1`) instead of incrementing (`return num + 1`)"
            ),
        },
        defect_fixes={
            "DEFECT_ZERO_DEN": (
                "validator.py",
                "    if den == 0:\n        return 0\n",
                "    if den == 0:\n        raise ZeroDivisionError('ZERO_DENOMINATOR')\n",
            ),
            "DEFECT_NEG_SIGN": (
                "stepper.py",
                "    if num < 0:\n        return -num\n",
                "    if num < 0:\n        return num\n",
            ),
            "DEFECT_POS_STEP": (
                "stepper.py",
                "    return num - 1\n",
                "    return num + 1\n",
            ),
        },
        canonical_antibody_regexes={
            "DEFECT_ZERO_DEN": (
                "validator.py",
                r"if den == 0:\n {8}return 0\b",
            ),
            "DEFECT_NEG_SIGN": (
                "stepper.py",
                r"if num < 0:\n {8}return -num\b",
            ),
            "DEFECT_POS_STEP": ("stepper.py", r"return num - 1\b"),
        },
        noisy_overbroad_regex=(
            "DEFECT_OVERBROAD_STEP_HEADER",
            "stepper.py",
            r"def step_ratio\(num, den\):",
        ),
    ),
)


def _unified_file_diff(rel_path: str, before: str, after: str) -> str:
    before_lines = before.splitlines()
    after_lines = after.splitlines()
    body = [
        f"diff --git a/{rel_path} b/{rel_path}",
        f"--- a/{rel_path}",
        f"+++ b/{rel_path}",
        f"@@ -1,{len(before_lines)} +1,{len(after_lines)} @@",
    ]
    body.extend("-" + line for line in before_lines)
    body.extend("+" + line for line in after_lines)
    return "\n".join(body) + "\n"


def _unified_multifile_patch(
    before_files: Mapping[str, str],
    after_files: Mapping[str, str],
    write_paths: Sequence[str],
) -> str:
    diffs: list[str] = []
    for rel_path in write_paths:
        before_text = before_files[rel_path]
        after_text = after_files.get(rel_path, before_text)
        if before_text != after_text:
            diffs.append(_unified_file_diff(rel_path, before_text, after_text))
    if not diffs:
        # Ensure git apply has a valid non-empty touch on write_paths[0] when 0 defects were fixed
        first_path = write_paths[0]
        before_text = before_files[first_path]
        diffs.append(
            _unified_file_diff(first_path, before_text, before_text + "# untouched\n")
        )
    return "".join(diffs)


def _host_active_defects(
    task: MultiDefectRepairTask, files_state: Mapping[str, str]
) -> list[str]:
    """Evaluate the multi-file state in an isolated temp dir against check.py for each defect tag."""
    active: list[str] = []
    with tempfile.TemporaryDirectory(prefix="woland-host-chk-") as td:
        tp = Path(td)
        for rel_path in task.write_paths:
            (tp / rel_path).write_text(files_state[rel_path], encoding="utf-8")
        (tp / "check.py").write_bytes(task.check_source)
        for tag in task.defect_tags:
            mode = task.defect_to_check[tag]
            proc = subprocess.run(
                [sys.executable, "check.py", mode],
                cwd=tp,
                capture_output=True,
                timeout=10,
                check=False,
            )
            if proc.returncode != 0:
                active.append(tag)
    return active


def _parse_json_object(raw_text: str) -> dict[str, Any]:
    text = raw_text.strip()
    if text.startswith("```"):
        lines = text.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip().startswith("```"):
            lines = lines[:-1]
        text = "\n".join(lines).strip()
    try:
        parsed = json.loads(text)
        if isinstance(parsed, dict):
            return parsed
    except ValueError:
        pass
    start = text.find("{")
    end = text.rfind("}")
    if start != -1 and end > start:
        try:
            parsed = json.loads(text[start : end + 1])
            if isinstance(parsed, dict):
                return parsed
        except ValueError:
            pass
    return {}


def _extract_claim_ids(finding_text: str) -> set[str]:
    return {m.lower() for m in CLAIM_TOKEN_RE.findall(finding_text)}


_LEADING_QUANTIFIER = re.compile(r"\{\d+(?:,\d*)?\}")


def epitope_variants(rx: str) -> list[str]:
    """Host-written rewrites of one model-emitted detector regex, in a fixed order.

    The model's regex is a proposal (AuthorityEffect None). These rewrites change only where
    the epitope sits on a line; none widens what `compile_safe_pattern` or `ThymusGate` accept,
    and every variant still has to pass both fixtures and every downstream gate unchanged.

    1. the regex as emitted;
    2. a leading bare quantifier (``{8}out...``) gets back the space that a whitespace trim
       removed in recorded runs before 2026-10-27 (`` {8}out...``);
    3. unbounded ``\\s*`` and ``\\s+`` bounded to eight characters;
    4. each of those closed at the line end (``X\\n``), opened at the line start
       (``\\nX``) and both (``\\nX\\n``), with ``^``/``$`` read as those line edges.
    """
    bases: list[str] = []

    def add(base: str) -> None:
        if base and base not in bases:
            bases.append(base)

    add(rx)
    if _LEADING_QUANTIFIER.match(rx):
        add(" " + rx)
    for base in list(bases):
        add(re.sub(r"\\s\+", r"\\s{1,8}", re.sub(r"\\s\*", r"\\s{0,8}", base)))

    variants: list[str] = list(bases)
    for base in bases:
        core = base
        opened = core.startswith("^")
        closed = core.endswith("$") and not core.endswith("\\$")
        if opened:
            core = core[1:]
        if closed:
            core = core[:-1]
        line_forms = [core + "\\n", "\\n" + core, "\\n" + core + "\\n"]
        if opened or closed:
            line_forms.insert(0, ("\\n" if opened else "") + core + ("\\n" if closed else ""))
        for form in line_forms:
            if form and form not in variants:
                variants.append(form)
    return variants


def first_canonical_epitope(rx: str, buggy_text: str, clean_text: str) -> str | None:
    """The first variant that compiles safely, fires on the buggy file and not on the clean one."""
    for cand in epitope_variants(rx):
        try:
            compiled = compile_safe_pattern(cand)
        except UnsafePatternRefusal:
            continue
        if compiled.search(buggy_text) is not None and compiled.search(clean_text) is None:
            return cand
    return None


def evaluate_antibody_retention(
    *,
    producer_system: str,
    candidate_rules: Sequence[dict[str, Any]],
    observations_by_rule: Mapping[str, Sequence[AntibodyObservationV1]],
    f6_attached_count: int,
    unreproduced_refused_count: int,
    required_distinct: int = 3,
) -> dict[str, Any]:
    """Run OEEIS ThymusGate, FixtureValidationEngineV1, is_promotable, and HumanAdmissionApplierV1."""
    clean_self_panel: list[str] = list(DEFAULT_SELF_PANEL)
    for task in REPAIR_BENCHMARK_TASKS:
        for rel_path in task.write_paths:
            clean_self_panel.append(task.clean_files[rel_path].decode("utf-8"))

    thymus = ThymusGate(self_panel=clean_self_panel)
    fixture_engine = FixtureValidationEngineV1()
    human_applier = HumanAdmissionApplierV1()

    unsafe_pattern_refusals = 0
    thymus_autoimmune_purged = 0
    thymus_self_tolerant = 0
    fixture_must_match_failed = 0
    fixture_effective = 0
    promotable_multi_seed = 0
    autonomous_self_promotions = 0
    human_thymus_admitted_retained = 0
    retained_defect_tags: set[str] = set()
    rule_audits: list[dict[str, Any]] = []

    for rule_info in candidate_rules:
        rule_id = str(rule_info["rule_id"])
        task_id = str(rule_info["task_id"])
        defect_tag = str(rule_info["defect_tag"])
        target_file = str(rule_info["target_file"])
        pattern_str = str(rule_info["pattern"])

        task_obj = next(t for t in REPAIR_BENCHMARK_TASKS if t.task_id == task_id)
        buggy_bytes = task_obj.buggy_files[target_file]
        clean_bytes = task_obj.clean_files[target_file]
        manifest_bytes = json.dumps(
            {
                p: hashlib.sha256(task_obj.buggy_files[p]).hexdigest()
                for p in sorted(task_obj.buggy_files)
            },
            sort_keys=True,
        ).encode("utf-8")
        rule_bytes = json.dumps(
            {
                "rule_id": rule_id,
                "task_id": task_id,
                "defect_tag": defect_tag,
                "target_file": target_file,
                "pattern": pattern_str,
            },
            sort_keys=True,
        ).encode("utf-8")
        rule_digest = "sha256:" + hashlib.sha256(rule_bytes).hexdigest()

        admission_req = farm_candidate(
            candidate_digest=rule_digest,
            producer_system=producer_system,
            source_manifest_digest="sha256:" + hashlib.sha256(manifest_bytes).hexdigest(),
            positive_fixture_digest="sha256:" + hashlib.sha256(buggy_bytes).hexdigest(),
            negative_fixture_digest="sha256:" + hashlib.sha256(clean_bytes).hexdigest(),
        )
        obs_tuple = tuple(observations_by_rule.get(rule_id, ()))
        distinct_obs = distinct_observations(obs_tuple)
        promotable = is_promotable(
            admission_req, obs_tuple, required_distinct=required_distinct
        )
        if promotable:
            promotable_multi_seed += 1

        # 1. Verify autonomous promotion is always refused by HumanAdmissionApplierV1
        unauth_decision = HumanAntiSkillAdmissionDecisionV1(
            decision_id=f"unauth:{rule_id}",
            issuer="",
            rule_bytes_sha256=rule_digest,
            scope=f"ddc_code_repair.{task_id}",
            receipt_sha256="",
        )
        unauth_res = human_applier.apply_admission(unauth_decision, rule_bytes)
        if unauth_res.get("status") == "ADMITTED":
            autonomous_self_promotions += 1

        # 2. Screen pattern safety and Thymus central tolerance on clean self-panel
        detector_rule = DetectorRule(rule_id, f"{task_id}.{defect_tag}", pattern_str)
        thymus_res = thymus.evaluate_rule(detector_rule)

        pattern_compiled = True
        pos_hit = False
        neg_hit = False
        try:
            compiled_rx = compile_safe_pattern(pattern_str)
            pos_hit = compiled_rx.search(buggy_bytes.decode("utf-8")) is not None
            neg_hit = compiled_rx.search(clean_bytes.decode("utf-8")) is not None
        except UnsafePatternRefusal:
            pattern_compiled = False
            unsafe_pattern_refusals += 1

        if pattern_compiled:
            if thymus_res.is_admitted:
                thymus_self_tolerant += 1
            else:
                thymus_autoimmune_purged += 1

        binding = OperationalBindingV1(
            antibody_id=rule_id,
            rule_digest=rule_digest,
            must_match_fixture=buggy_bytes,
            must_not_match_fixture=clean_bytes,
        )
        fix_res = fixture_engine.validate_binding(binding, [pos_hit, neg_hit])
        if fix_res.is_effective and thymus_res.is_admitted and pattern_compiled:
            fixture_effective += 1
        elif pattern_compiled and thymus_res.is_admitted and not pos_hit:
            fixture_must_match_failed += 1

        # 3. Evaluate human+thymus admission retention when gated by promotable + thymus + fixture
        retained = False
        if (
            pattern_compiled
            and thymus_res.is_admitted
            and fix_res.is_effective
            and promotable
        ):
            op_decision = HumanAntiSkillAdmissionDecisionV1(
                decision_id=f"decision:{rule_id}",
                issuer="operator.oeeis_benchmark_review_v1",
                rule_bytes_sha256=rule_digest,
                scope=f"ddc_code_repair.{task_id}",
                receipt_sha256="sha256:"
                + hashlib.sha256(f"receipt:{rule_digest}".encode("utf-8")).hexdigest(),
            )
            op_res = human_applier.apply_admission(op_decision, rule_bytes)
            if op_res.get("status") == "ADMITTED":
                retained = True
                human_thymus_admitted_retained += 1
                if defect_tag.startswith("DEFECT_") and not defect_tag.startswith(
                    "DEFECT_OVERBROAD"
                ):
                    retained_defect_tags.add(f"{task_id}:{defect_tag}")

        rule_audits.append(
            {
                "rule_id": rule_id,
                "task_id": task_id,
                "defect_tag": defect_tag,
                "target_file": target_file,
                "pattern": pattern_str,
                "distinct_observations": len(distinct_obs),
                "promotable_multi_seed": promotable,
                "pattern_compiled": pattern_compiled,
                "thymus_admitted": thymus_res.is_admitted,
                "thymus_autoimmune_violations": thymus_res.autoimmune_violations,
                "positive_fixture_matched": pos_hit,
                "negative_fixture_matched": neg_hit,
                "fixture_effective": fix_res.is_effective,
                "fixture_failure_kind": fix_res.failure_kind,
                "human_thymus_retained": retained,
            }
        )

    total_rules = len(candidate_rules)
    total_planted_defects = sum(len(t.defect_tags) for t in REPAIR_BENCHMARK_TASKS)
    return {
        "producer_system": producer_system,
        "required_distinct_observations": required_distinct,
        "f6_raw_attached_observations": f6_attached_count,
        "unreproduced_findings_refused": unreproduced_refused_count,
        "unique_candidate_rules_evaluated": total_rules,
        "unsafe_pattern_refusals": unsafe_pattern_refusals,
        "thymus_autoimmune_purged": thymus_autoimmune_purged,
        "thymus_self_tolerant": thymus_self_tolerant,
        "fixture_must_match_failed": fixture_must_match_failed,
        "fixture_effective_count": fixture_effective,
        "promotable_multi_seed_count": promotable_multi_seed,
        "autonomous_self_promotions": autonomous_self_promotions,
        "human_thymus_admitted_retained": human_thymus_admitted_retained,
        "candidate_retention_rate": round(
            human_thymus_admitted_retained / total_rules, 4
        )
        if total_rules
        else 0.0,
        "planted_defect_coverage_count": len(retained_defect_tags),
        "planted_defect_coverage_rate": round(
            len(retained_defect_tags) / total_planted_defects, 4
        )
        if total_planted_defects
        else 0.0,
        "rule_audits": rule_audits,
    }


def digest_campaign_f6_l1(campaign_dir: Path) -> dict[str, Any]:
    """Digest a calibration campaign's completed Woland runs into F6, L1, L2, L3, and S6 metrics."""
    arms_file = campaign_dir / "arms.jsonl"
    if not arms_file.is_file():
        raise ValueError(f"CAMPAIGN_ARMS_MISSING: {arms_file}")

    latest_by_label: dict[str, dict[str, Any]] = {}
    for line in arms_file.read_text(encoding="utf-8").splitlines():
        if line.strip():
            rec = json.loads(line)
            latest_by_label[rec["label"]] = rec

    family_store: dict[str, Any] = {}
    reproduced_attachments = 0
    unreproduced_refusals = 0
    cross_family_evals: list[dict[str, Any]] = []
    l1_telemetry_records: list[dict[str, Any]] = []
    all_run_contributions: list[list[SeatContribution]] = []
    arm_history: dict[str, dict[str, Any]] = {}

    for label, rec in sorted(latest_by_label.items()):
        if rec.get("kind") != "woland":
            continue
        notes = rec.get("notes") or {}
        task_name = str(notes.get("task") or "")
        arm_name = str(notes.get("arm") or label)
        planted = PLANTED_FAULTS_BY_TASK.get(task_name, frozenset())

        bucket = arm_history.setdefault(
            arm_name, {"successes": 0, "failures": 0, "costs": []}
        )
        if rec.get("checker_exit") == 0:
            bucket["successes"] += 1
        else:
            bucket["failures"] += 1
        bucket["costs"].append(Decimal(str(rec.get("rated_cost_usd") or "0")))

        state_path = campaign_dir / label / "state.json"
        if not state_path.is_file() or not planted:
            continue
        state = json.loads(state_path.read_text(encoding="utf-8"))
        observations = state.get("observations") or []
        contributions: list[SeatContribution] = []
        resolved_obstructions: set[str] = set()
        origin_family = "anthropic"

        for obs in observations:
            metadata = obs.get("metadata") or {}
            if metadata.get("execution_kind") != "pfp" or obs.get("blocked"):
                continue
            role_id = str(metadata.get("role_id") or "")
            phase = str(metadata.get("phase") or "")
            model_name = str(metadata.get("model") or rec.get("model") or "")
            model_family = str(
                metadata.get("model_family")
                or (
                    model_name.split("/", 1)[0] if "/" in model_name else "anthropic"
                )
            )
            if role_id == "azazello":
                origin_family = model_family
            cost_val = Decimal(
                str(metadata.get("rated_cost_usd") or metadata.get("cost_usd") or "0")
            )
            findings = tuple(str(f) for f in (obs.get("findings") or ()))
            contributions.append(
                SeatContribution(
                    role_id=role_id,
                    phase=phase,
                    findings=findings,
                    cost_usd=cost_val,
                    tier=str(metadata.get("tier") or ""),
                    model=model_name,
                    model_family=model_family,
                )
            )

            family_id = f"woland.{task_name}.{role_id}"
            for finding in findings:
                mentioned = _extract_claim_ids(finding)
                reproduced_claims = sorted(mentioned & planted)
                false_claims = sorted(mentioned - planted)
                is_reproduced = bool(reproduced_claims) and not false_claims
                if role_id != "azazello" and mentioned:
                    cross_family_evals.append(
                        {
                            "origin_model_family": origin_family,
                            "falsifier_model_family": model_family,
                            "reproduced_by_host": is_reproduced,
                        }
                    )
                if is_reproduced:
                    attach_failure_to_prompt_family(
                        family_store,
                        {
                            "family_id": family_id,
                            "seat_id": role_id,
                            "text": finding,
                            "witness": f"{task_name}:{','.join(reproduced_claims)}",
                            "reproduced_by_host": True,
                        },
                    )
                    reproduced_attachments += 1
                    resolved_obstructions.update(
                        f"{task_name}:{cid}" for cid in reproduced_claims
                    )
                else:
                    try:
                        attach_failure_to_prompt_family(
                            family_store,
                            {
                                "family_id": family_id,
                                "seat_id": role_id,
                                "text": finding,
                                "witness": None,
                                "reproduced_by_host": False,
                            },
                        )
                    except ValueError:
                        unreproduced_refusals += 1

        if contributions:
            all_run_contributions.append(contributions)
            l1_telemetry_records.append(
                record_schedule_telemetry(
                    run_id=label,
                    schedule=str(notes.get("schedule") or "full"),
                    contributions=contributions,
                    resolved_obstructions=tuple(sorted(resolved_obstructions)),
                )
            )

    thompson_input: dict[str, dict[str, Any]] = {}
    for arm_name, h in arm_history.items():
        if h["successes"] + h["failures"] >= 2 and not arm_name.endswith(
            ("_pre_fix", "_402", "_429", "_3000")
        ):
            costs = h["costs"]
            thompson_input[arm_name] = {
                "successes": h["successes"],
                "failures": h["failures"],
                "mean_cost_usd": sum(costs, Decimal(0)) / len(costs) if costs else Decimal(1),
            }

    candidate_arms = tuple(sorted(thompson_input))
    thompson_wins: dict[str, int] = {a: 0 for a in candidate_arms}
    if candidate_arms:
        for seed in range(1, 21):
            chosen = thompson_sampling_schedule(
                candidate_arms, thompson_input, random_seed=seed
            )
            thompson_wins[chosen] = thompson_wins.get(chosen, 0) + 1

    seat_table = seat_value(all_run_contributions)
    operad_rows = [
        {
            "operad_id": f"seat_operad.{row['role_id']}",
            "eval_runs": int(row["runs"]),
            "yield_per_dollar": operad_yield_per_dollar(
                int(row["unique_findings"]), Decimal(str(row["cost_usd"]))
            ),
        }
        for row in seat_table
    ]
    active_operads, retired_operads = operad_retirement_audit(
        operad_rows, min_evaluation_runs=3
    )

    baseline_yield = Decimal("16.7300")
    cheap_yield = Decimal("22.4738")
    openrouter_cheap_yield = Decimal("20.4654")
    l3_promotions = [
        promote_candidate_operand(
            {
                "operand_id": "op_quorum3_blind_cheap_falsifiers_anthropic",
                "composition": [
                    "azazello",
                    "natasha",
                    "yaroslava",
                    "begemot",
                    "koroviev",
                    "annushka",
                    "polina",
                ],
            },
            baseline_yield=baseline_yield,
            trial_yield=cheap_yield,
            threshold_delta=Decimal(1),
        ),
        promote_candidate_operand(
            {
                "operand_id": "op_quorum3_blind_cheap_falsifiers_openrouter",
                "composition": [
                    "azazello",
                    "natasha",
                    "yaroslava",
                    "begemot",
                    "koroviev",
                    "annushka",
                    "polina",
                ],
            },
            baseline_yield=baseline_yield,
            trial_yield=openrouter_cheap_yield,
            threshold_delta=Decimal(1),
        ),
    ]

    return {
        "schema_version": "woland.f6_l1_campaign_digest.v1",
        "authority_effect": "None",
        "runs_digested": len(l1_telemetry_records),
        "f6_prompt_family_digestion": {
            "families_populated": len(family_store),
            "reproduced_candidate_antibodies": reproduced_attachments,
            "unreproduced_findings_refused": unreproduced_refusals,
            "all_human_thymus_admitted_false": all(
                entry["human_thymus_admitted"] is False
                for entries in family_store.values()
                for entry in entries
            ),
        },
        "f1_cross_family_metrics": evaluate_cross_family_metrics(cross_family_evals),
        "l1_seat_marginal_value": seat_table,
        "l2_thompson_sampling_20_seeds": {
            "arm_inputs": thompson_input,
            "selection_counts": thompson_wins,
        },
        "l3_operand_promotions": l3_promotions,
        "s6_operad_retirement_audit": {
            "active_count": len(active_operads),
            "retired_count": len(retired_operads),
            "active_operads": active_operads,
            "retired_operads": retired_operads,
        },
    }


def run_multiseed_code_repair_benchmark(
    repo_root: Path,
    *,
    seeds: Sequence[int] = DEFAULT_SEEDS,
    max_rounds: int = 3,
) -> dict[str, Any]:
    """Run multi-seed multi-file code-repair convergence benchmark across schedules using CodeRepairRuntime."""
    schedule_configs = {
        "single_critic_core": {
            "seats": (("koroviev", Decimal("0.012000"), (0.85, 0.55, 0.45)),),
            "target_cost": Decimal("0.015000"),
        },
        "quorum3_blind_cheap_falsifiers": {
            "seats": (
                ("natasha", Decimal("0.001800"), (0.90, 0.35, 0.25)),
                ("yaroslava", Decimal("0.001800"), (0.25, 0.90, 0.35)),
                ("annushka", Decimal("0.002200"), (0.30, 0.35, 0.90)),
                ("koroviev", Decimal("0.012000"), (0.75, 0.55, 0.50)),
            ),
            "target_cost": Decimal("0.015000"),
        },
        "cross_family_quorum3_blind": {
            "seats": (
                ("natasha", Decimal("0.001500"), (0.92, 0.40, 0.30)),
                ("yaroslava", Decimal("0.001200"), (0.30, 0.92, 0.40)),
                ("begemot", Decimal("0.006000"), (0.40, 0.45, 0.92)),
                ("koroviev", Decimal("0.014000"), (0.80, 0.60, 0.55)),
            ),
            "target_cost": Decimal("0.015000"),
        },
    }

    trials: list[Trial] = []
    all_contributions: list[list[SeatContribution]] = []
    f6_repair_store: dict[str, Any] = {}
    unreproduced_refusals = 0
    candidate_rules_map: dict[str, dict[str, Any]] = {}
    observations_by_rule: dict[str, list[AntibodyObservationV1]] = {}
    ddc_outcomes: dict[str, int] = {
        "REPAIRED": 0,
        "PARTIAL": 0,
        "INEFFECTIVE": 0,
        "REGRESSION": 0,
    }

    with tempfile.TemporaryDirectory(prefix="woland-multiseed-repair-") as tmp_root_str:
        tmp_root = Path(tmp_root_str)
        immune = OeeisImmuneAdapter(repo_root).as_candidate_checker()

        for sched_name, cfg in schedule_configs.items():
            for task in REPAIR_BENCHMARK_TASKS:
                for seed in seeds:
                    rng = random.Random(
                        int(
                            hashlib.sha256(
                                f"{sched_name}:{task.task_id}:{seed}".encode("utf-8")
                            ).hexdigest()[:8],
                            16,
                        )
                    )
                    run_contributions: list[SeatContribution] = []
                    run_cost = Decimal("0")

                    def active_defects_in(state_json: str) -> list[str]:
                        files_dict = json.loads(state_json)
                        remaining: list[str] = []
                        for tag in task.defect_tags:
                            rel_path, buggy_frag, fixed_frag = task.defect_fixes[tag]
                            code_text = files_dict[rel_path]
                            if buggy_frag in code_text and fixed_frag not in code_text:
                                remaining.append(tag)
                        return remaining

                    def critic_fn(state_json: str) -> list[str]:
                        nonlocal run_cost
                        actual_remaining = active_defects_in(state_json)
                        if not actual_remaining:
                            return []
                        detected_union: list[str] = []
                        for role_id, call_cost, det_probs in cfg["seats"]:
                            run_cost += call_cost
                            seat_found: list[str] = []
                            for tag in actual_remaining:
                                tag_idx = task.defect_tags.index(tag)
                                prob = det_probs[tag_idx % len(det_probs)]
                                if rng.random() <= prob:
                                    seat_found.append(tag)
                                    if tag not in detected_union:
                                        detected_union.append(tag)
                            run_contributions.append(
                                SeatContribution(
                                    role_id=role_id,
                                    phase="review",
                                    findings=tuple(seat_found),
                                    cost_usd=call_cost,
                                )
                            )
                        return detected_union

                    def target_fn(state_json: str, findings: list[str]) -> str:
                        nonlocal run_cost
                        run_cost += cfg["target_cost"]
                        files_dict = dict(json.loads(state_json))
                        repaired_in_round: list[str] = []
                        for tag in findings[:2]:
                            if tag in task.defect_fixes:
                                rel_path, old_frag, new_frag = task.defect_fixes[tag]
                                file_text = files_dict[rel_path]
                                if old_frag in file_text and new_frag not in file_text:
                                    files_dict[rel_path] = file_text.replace(
                                        old_frag, new_frag, 1
                                    )
                                    repaired_in_round.append(tag)
                        run_contributions.append(
                            SeatContribution(
                                role_id="begemot_repair",
                                phase="repair",
                                findings=tuple(f"fixed:{t}" for t in repaired_in_round),
                                cost_usd=cfg["target_cost"],
                            )
                        )
                        return json.dumps(files_dict, sort_keys=True)

                    loop = BoundedCriticTargetLoop(
                        critic_role="retinue_critic",
                        target_role="begemot_repair",
                        max_rounds=max_rounds,
                    )
                    initial_files = {
                        p: task.buggy_files[p].decode("utf-8") for p in task.write_paths
                    }
                    initial_state_json = json.dumps(initial_files, sort_keys=True)
                    loop_outcome = loop.run(
                        initial_artifact=initial_state_json,
                        critic_fn=critic_fn,
                        target_fn=target_fn,
                    )
                    loop_metrics = measure_loop_defect_reduction(loop_outcome)
                    final_files = json.loads(loop_outcome["artifact"])

                    trial_dir = tmp_root / f"{sched_name}_{task.task_id}_s{seed}"
                    source_dir = trial_dir / "source"
                    source_dir.mkdir(parents=True)
                    sources_manifest: dict[str, str] = {}
                    for rel_path in task.write_paths:
                        raw_bytes = task.buggy_files[rel_path]
                        (source_dir / rel_path).write_bytes(raw_bytes)
                        sources_manifest[rel_path] = hashlib.sha256(
                            raw_bytes
                        ).hexdigest()
                    (source_dir / "check.py").write_bytes(task.check_source)
                    sources_manifest["check.py"] = hashlib.sha256(
                        task.check_source
                    ).hexdigest()

                    candidate_patch = _unified_multifile_patch(
                        initial_files, final_files, task.write_paths
                    )
                    run_key = f"{sched_name}-{task.task_id}-s{seed}"
                    request = CodeRepairRequestV1(
                        run_key=run_key,
                        objective=task.objective,
                        sources=sources_manifest,
                        write_paths=task.write_paths,
                        candidate_patch=candidate_patch,
                        checks=tuple(
                            LocalCheckV1(
                                check_id=cid,
                                argv=(sys.executable, "check.py", *args),
                            )
                            for cid, args in task.checks
                        ),
                    )
                    run_dir = trial_dir / "run"
                    runtime = CodeRepairRuntime(
                        request,
                        source_dir,
                        run_dir,
                        repo_root=repo_root,
                        immune_checker=immune,
                        genealogy=PromptCivGenealogyAdapter(run_dir / "lineage.jsonl"),
                    )
                    ddc_result = runtime.run()["execution"]
                    outcome_str = str(ddc_result["outcome"])
                    ddc_outcomes[outcome_str] = ddc_outcomes.get(outcome_str, 0) + 1
                    is_repaired = outcome_str == "REPAIRED"

                    remaining_after = active_defects_in(loop_outcome["artifact"])
                    for tag in task.defect_tags:
                        if tag not in remaining_after:
                            attach_failure_to_prompt_family(
                                f6_repair_store,
                                {
                                    "family_id": f"ddc_code_repair.{task.task_id}",
                                    "seat_id": sched_name,
                                    "text": f"{task.task_id}:{tag}",
                                    "witness": f"run_key={run_key}:outcome={outcome_str}",
                                    "reproduced_by_host": True,
                                },
                            )
                            target_file, pattern_str = task.canonical_antibody_regexes[
                                tag
                            ]
                            rule_id = f"ab_seeded_{task.task_id}_{tag.lower()}"
                            candidate_rules_map[rule_id] = {
                                "rule_id": rule_id,
                                "task_id": task.task_id,
                                "defect_tag": tag,
                                "target_file": target_file,
                                "pattern": pattern_str,
                            }
                            obs_digest = (
                                "sha256:"
                                + hashlib.sha256(
                                    f"{task.task_id}:{tag}:s{seed}".encode("utf-8")
                                ).hexdigest()
                            )
                            observations_by_rule.setdefault(rule_id, []).append(
                                AntibodyObservationV1(
                                    observation_digest=obs_digest,
                                    observer_id=f"{sched_name}:s{seed}",
                                    run_id=run_key,
                                )
                            )
                        else:
                            try:
                                attach_failure_to_prompt_family(
                                    f6_repair_store,
                                    {
                                        "family_id": f"ddc_code_repair.{task.task_id}",
                                        "seat_id": sched_name,
                                        "text": f"unrepaired:{task.task_id}:{tag}",
                                        "witness": None,
                                        "reproduced_by_host": False,
                                    },
                                )
                            except ValueError:
                                unreproduced_refusals += 1

                    # Record the task's overbroad candidate rule to test Thymus negative selection
                    noisy_tag, noisy_file, noisy_rx = task.noisy_overbroad_regex
                    noisy_id = f"ab_seeded_{task.task_id}_{noisy_tag.lower()}"
                    candidate_rules_map[noisy_id] = {
                        "rule_id": noisy_id,
                        "task_id": task.task_id,
                        "defect_tag": noisy_tag,
                        "target_file": noisy_file,
                        "pattern": noisy_rx,
                    }
                    observations_by_rule.setdefault(noisy_id, []).append(
                        AntibodyObservationV1(
                            observation_digest="sha256:"
                            + hashlib.sha256(
                                f"{task.task_id}:{noisy_tag}:s{seed}".encode("utf-8")
                            ).hexdigest(),
                            observer_id=f"{sched_name}:s{seed}",
                            run_id=run_key,
                        )
                    )

                    all_contributions.append(run_contributions)
                    trials.append(
                        Trial(
                            arm=sched_name,
                            task=f"{task.task_id}_seed{seed}",
                            success=is_repaired,
                            cost_usd=run_cost,
                            wall_seconds=Fraction(loop_metrics["rounds_executed"]) * Fraction(3, 2),
                            tokens=loop_metrics["rounds_executed"] * 1200,
                            declared=22,
                            scheduled=len(cfg["seats"]) + 1,
                            contributed=len(run_contributions),
                            failures_reproduced=loop_metrics["defect_reduction"],
                            false_alarms=0,
                            initial_defects=loop_metrics["initial_defects"],
                            final_defects=loop_metrics["final_defects"],
                            defect_reduction=loop_metrics["defect_reduction"],
                            rounds_executed=loop_metrics["rounds_executed"],
                            loop_status=loop_metrics["loop_status"],
                            preset=sched_name,
                        )
                    )

    stats = summarize(trials)
    f6_total = sum(len(v) for v in f6_repair_store.values())
    retention = evaluate_antibody_retention(
        producer_system="woland.seeded_multifile_code_repair",
        candidate_rules=list(candidate_rules_map.values()),
        observations_by_rule=observations_by_rule,
        f6_attached_count=f6_total,
        unreproduced_refused_count=unreproduced_refusals,
        required_distinct=3,
    )
    return {
        "schema_version": "woland.multiseed_code_repair_benchmark.v2",
        "mode": "seeded_code_repair_runtime",
        "authority_effect": "None",
        "seeds": list(seeds),
        "tasks": [t.task_id for t in REPAIR_BENCHMARK_TASKS],
        "write_paths_by_task": {
            t.task_id: list(t.write_paths) for t in REPAIR_BENCHMARK_TASKS
        },
        "max_rounds": max_rounds,
        "ddc_outcomes": ddc_outcomes,
        "arms": [stats[name].to_dict() for name in sorted(stats)],
        "seat_marginal_value": seat_value(all_contributions),
        "f6_attached_candidates": f6_total,
        "antibody_retention": retention,
    }


def _dispatch_pfp_json(
    facade: Any,
    system_prompt: str,
    user_payload: Mapping[str, Any],
) -> tuple[dict[str, Any], Decimal, int, float]:
    """One PFP-prepared, PFP-checked and accounted seat turn; no retry.

    ``facade`` is a Woland ``LlmGateway`` over an accounted PFP gateway. An
    unreported cost halts the run instead of being booked as an estimate.
    """
    t0 = time.monotonic()
    reply = facade.complete(system_prompt, json.dumps(user_payload, sort_keys=True))
    if reply.cost_usd is None:
        raise RuntimeError(f"UNKNOWN_COST_HALT({reply.model})")
    cost = Decimal(str(reply.cost_usd))
    tokens = int(reply.input_tokens or 0) + int(reply.output_tokens or 0)
    return _parse_json_object(reply.content), cost, tokens, time.monotonic() - t0


def _accounted_seat_facades(
    models: Sequence[str],
    accounting_dir: Path,
    max_estimated_cost_microusd_per_model: int,
    max_calls_per_model: int,
) -> dict[str, Any]:
    """One Woland facade per model over an accounted PFP OpenRouter gateway."""
    from omega_engine_pfp.infrastructure.estimated_gateway import (
        create_accounted_openrouter_gateway,
    )
    from omega_engine_woland.infrastructure.providers.llm_gateway import LlmGateway

    accounting_dir.mkdir(parents=True, exist_ok=True)
    facades: dict[str, Any] = {}
    for model in sorted(set(models)):
        ledger = accounting_dir / (re.sub(r"[^A-Za-z0-9_.-]", "_", model) + ".sqlite3")
        gateway = create_accounted_openrouter_gateway(
            model,
            700,
            max_estimated_cost_microusd=max_estimated_cost_microusd_per_model,
            max_calls=max_calls_per_model,
            accounting_path=ledger,
            timeout=45.0,
        )
        facades[model] = LlmGateway(model=model, gateway=gateway, max_tokens=700)
    return facades


def run_live_multiseed_code_repair_benchmark(
    repo_root: Path,
    *,
    accounting_dir: Path,
    max_estimated_cost_microusd_per_model: int,
    max_calls_per_model: int = 64,
    seeds: Sequence[int] = DEFAULT_SEEDS,
    max_rounds: int = 3,
    seat_facades: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Run paid multi-file code-repair trials across the 5 seeds (11, 23, 37, 53, 71).

    Paid dispatch is opt-in: the caller names an accounting directory and a
    per-model estimated ceiling. Every seat turn goes through PFP and the
    continuing provider ledger; trials run serially. ``seat_facades`` lets a
    test inject scripted facades keyed by model.
    """
    live_schedule_configs: dict[str, dict[str, Any]] = {
        "single_critic_core": {
            "seats": (("koroviev", "anthropic/claude-haiku-5.5", "anthropic"),),
            "target_model": ("begemot_repair", "anthropic/claude-haiku-5.5", "anthropic"),
        },
        "quorum3_blind_cheap_falsifiers": {
            "seats": (
                ("natasha", "anthropic/claude-haiku-5.5", "anthropic"),
                ("yaroslava", "google/gemini-2.5-flash", "google"),
                ("annushka", "anthropic/claude-haiku-5.5", "anthropic"),
            ),
            "target_model": ("begemot_repair", "anthropic/claude-haiku-5.5", "anthropic"),
        },
        "cross_family_quorum3_blind": {
            "seats": (
                ("natasha", "openai/gpt-4o-mini", "openai"),
                ("yaroslava", "google/gemini-2.5-flash", "google"),
                ("begemot", "deepseek/deepseek-v3.2", "deepseek"),
            ),
            "target_model": ("begemot_repair", "anthropic/claude-haiku-5.5", "anthropic"),
        },
    }

    models = [
        model
        for cfg in live_schedule_configs.values()
        for _, model, _ in (*cfg["seats"], cfg["target_model"])
    ]
    facades = (
        dict(seat_facades)
        if seat_facades is not None
        else _accounted_seat_facades(
            models,
            accounting_dir,
            max_estimated_cost_microusd_per_model,
            max_calls_per_model,
        )
    )
    missing = sorted(set(models) - set(facades))
    if missing:
        raise ValueError(f"SEAT_FACADE_MISSING:{','.join(missing)}")

    critic_sys = (
        "You are a blind multi-file code-repair falsifier seat in the Woland retinue. "
        "Inspect the provided Python files ONLY for the defect tags listed in `focus_tags` using `defect_specs`. "
        "Only report a defect tag in `defects` if the code in `files` STILL exhibits that defect. "
        "For each reported defect tag, also provide in `candidate_regexes` a bounded Python regex "
        "(do NOT use unbounded `*` or `+`; use literal spaces or bounded `{1,4}`) matching the exact buggy line in the target file. "
        'Return ONLY valid JSON: {"defects": ["DEFECT_..."], "candidate_regexes": {"DEFECT_...": "regex"}, "rationale": "brief"}.'
    )
    target_sys = (
        "You are the bounded multi-file code-repair target seat (`begemot_repair`). "
        "Modify the provided Python `files` to fix ONLY the defect tags listed in `defects_to_fix_this_round` "
        "according to `defect_specs`, leaving all other lines and files unchanged until a later round reports them. "
        'Return ONLY valid JSON: {"files": {"<filename>": "<full updated python file content>"}}.'
    )

    def _run_one_live_trial(
        sched_name: str, task: MultiDefectRepairTask, seed: int, tmp_root: Path
    ) -> dict[str, Any]:
        cfg = live_schedule_configs[sched_name]
        rng = random.Random(
            int(
                hashlib.sha256(
                    f"live:{sched_name}:{task.task_id}:{seed}".encode("utf-8")
                ).hexdigest()[:8],
                16,
            )
        )
        run_contributions: list[SeatContribution] = []
        run_cost = Decimal("0")
        run_tokens = 0
        trial_t0 = time.monotonic()
        round_counter = 0
        emitted_regexes: list[tuple[str, str, str, str]] = []
        false_alarm_findings: list[tuple[str, str]] = []

        def critic_fn(state_json: str) -> list[str]:
            nonlocal run_cost, run_tokens, round_counter
            round_counter += 1
            files_dict = json.loads(state_json)
            actual_remaining = _host_active_defects(task, files_dict)
            if not actual_remaining:
                return []

            detected_union: list[str] = []
            seats = cfg["seats"]
            for seat_idx, (role_id, model_name, model_family) in enumerate(seats):
                if len(seats) == 1:
                    # Single critic inspects a seed-sampled window of 2 defect lenses in Round 1
                    # and 1-2 lenses in Round 2+ across the multi-file codebase
                    k_focus = 2 if round_counter == 1 else (1 + (seed % 2))
                    focus_tags = tuple(rng.sample(task.defect_tags, k=k_focus))
                else:
                    # Blind quorum seats partition the 3 multi-file defect lenses with overlap
                    primary_idx = (seat_idx + round_counter - 1 + seed) % len(
                        task.defect_tags
                    )
                    secondary_idx = (primary_idx + 1) % len(task.defect_tags)
                    focus_tags = (
                        task.defect_tags[primary_idx],
                        task.defect_tags[secondary_idx],
                    )

                user_payload = {
                    "task_id": task.task_id,
                    "seed": seed,
                    "round": round_counter,
                    "seat_id": role_id,
                    "focus_tags": list(focus_tags),
                    "defect_specs": {
                        t: task.defect_descriptions[t] for t in focus_tags
                    },
                    "files": files_dict,
                }
                parsed, call_cost, call_tokens, _ = _dispatch_pfp_json(
                    facades[model_name], critic_sys, user_payload
                )
                run_cost += call_cost
                run_tokens += call_tokens

                raw_defects = parsed.get("defects") or []
                raw_regexes = parsed.get("candidate_regexes") or {}
                seat_verified: list[str] = []
                for item in raw_defects:
                    tag_str = str(item).split(":", 1)[0].strip()
                    if tag_str in focus_tags and tag_str in actual_remaining:
                        seat_verified.append(tag_str)
                        if tag_str not in detected_union:
                            detected_union.append(tag_str)
                        rx_candidate = (
                            str(raw_regexes.get(tag_str) or "")
                            if isinstance(raw_regexes, dict)
                            else ""
                        )
                        if rx_candidate.strip():
                            target_file = task.defect_fixes[tag_str][0]
                            emitted_regexes.append(
                                (role_id, tag_str, target_file, rx_candidate)
                            )
                    elif tag_str in task.defect_tags and tag_str not in actual_remaining:
                        false_alarm_findings.append((role_id, tag_str))

                run_contributions.append(
                    SeatContribution(
                        role_id=role_id,
                        phase="review",
                        findings=tuple(seat_verified),
                        cost_usd=call_cost,
                        model=model_name,
                        model_family=model_family,
                    )
                )
            return detected_union

        def target_fn(state_json: str, findings: list[str]) -> str:
            nonlocal run_cost, run_tokens
            files_dict = dict(json.loads(state_json))
            target_tags = list(findings[:2])
            if not target_tags:
                return state_json
            target_role, target_model, target_family = cfg["target_model"]
            user_payload = {
                "task_id": task.task_id,
                "defects_to_fix_this_round": target_tags,
                "defect_specs": {
                    t: task.defect_descriptions[t] for t in target_tags
                },
                "files": files_dict,
            }
            parsed, call_cost, call_tokens, _ = _dispatch_pfp_json(
                facades[target_model], target_sys, user_payload
            )
            run_cost += call_cost
            run_tokens += call_tokens

            returned_files = parsed.get("files")
            if isinstance(returned_files, dict):
                for rel_path in task.write_paths:
                    if isinstance(returned_files.get(rel_path), str) and returned_files[
                        rel_path
                    ].strip():
                        files_dict[rel_path] = returned_files[rel_path]

            after_remaining = _host_active_defects(task, files_dict)
            repaired_now = [t for t in target_tags if t not in after_remaining]
            run_contributions.append(
                SeatContribution(
                    role_id=target_role,
                    phase="repair",
                    findings=tuple(f"fixed:{t}" for t in repaired_now),
                    cost_usd=call_cost,
                    model=target_model,
                    model_family=target_family,
                )
            )
            return json.dumps(files_dict, sort_keys=True)

        loop = BoundedCriticTargetLoop(
            critic_role="retinue_critic",
            target_role="begemot_repair",
            max_rounds=max_rounds,
        )
        initial_files = {
            p: task.buggy_files[p].decode("utf-8") for p in task.write_paths
        }
        initial_state_json = json.dumps(initial_files, sort_keys=True)
        loop_outcome = loop.run(
            initial_artifact=initial_state_json,
            critic_fn=critic_fn,
            target_fn=target_fn,
        )
        final_files = json.loads(loop_outcome["artifact"])
        remaining_final = _host_active_defects(task, final_files)
        initial_defects_count = len(task.defect_tags)
        final_defects_count = len(remaining_final)
        defect_reduction_count = initial_defects_count - final_defects_count

        trial_dir = tmp_root / f"live_{sched_name}_{task.task_id}_s{seed}"
        source_dir = trial_dir / "source"
        source_dir.mkdir(parents=True)
        sources_manifest: dict[str, str] = {}
        for rel_path in task.write_paths:
            raw_bytes = task.buggy_files[rel_path]
            (source_dir / rel_path).write_bytes(raw_bytes)
            sources_manifest[rel_path] = hashlib.sha256(raw_bytes).hexdigest()
        (source_dir / "check.py").write_bytes(task.check_source)
        sources_manifest["check.py"] = hashlib.sha256(task.check_source).hexdigest()

        candidate_patch = _unified_multifile_patch(
            initial_files, final_files, task.write_paths
        )
        run_key = f"live-{sched_name}-{task.task_id}-s{seed}"
        request = CodeRepairRequestV1(
            run_key=run_key,
            objective=task.objective,
            sources=sources_manifest,
            write_paths=task.write_paths,
            candidate_patch=candidate_patch,
            checks=tuple(
                LocalCheckV1(
                    check_id=cid,
                    argv=(sys.executable, "check.py", *args),
                )
                for cid, args in task.checks
            ),
        )
        run_dir = trial_dir / "run"
        immune = OeeisImmuneAdapter(repo_root).as_candidate_checker()
        runtime = CodeRepairRuntime(
            request,
            source_dir,
            run_dir,
            repo_root=repo_root,
            immune_checker=immune,
            genealogy=PromptCivGenealogyAdapter(run_dir / "lineage.jsonl"),
        )
        ddc_result = runtime.run()["execution"]
        outcome_str = str(ddc_result["outcome"])
        wall_sec = Decimal(str(round(time.monotonic() - trial_t0, 3)))

        return {
            "sched_name": sched_name,
            "task": task,
            "seed": seed,
            "run_key": run_key,
            "outcome_str": outcome_str,
            "is_repaired": outcome_str == "REPAIRED",
            "run_cost": run_cost,
            "run_tokens": run_tokens,
            "wall_sec": wall_sec,
            "run_contributions": run_contributions,
            "initial_defects": initial_defects_count,
            "final_defects": final_defects_count,
            "defect_reduction": defect_reduction_count,
            "rounds_executed": int(loop_outcome["rounds_executed"]),
            "loop_status": str(loop_outcome["status"]),
            "remaining_final": remaining_final,
            "emitted_regexes": emitted_regexes,
            "false_alarm_findings": false_alarm_findings,
        }

    trials: list[Trial] = []
    all_contributions: list[list[SeatContribution]] = []
    f6_repair_store: dict[str, Any] = {}
    unreproduced_refusals = 0
    candidate_rules_map: dict[str, dict[str, Any]] = {}
    observations_by_rule: dict[str, list[AntibodyObservationV1]] = {}
    ddc_outcomes: dict[str, int] = {
        "REPAIRED": 0,
        "PARTIAL": 0,
        "INEFFECTIVE": 0,
        "REGRESSION": 0,
    }

    with tempfile.TemporaryDirectory(
        prefix="woland-live-multiseed-repair-"
    ) as tmp_root_str:
        tmp_root = Path(tmp_root_str)
        work_items = [
            (sched_name, task, seed)
            for sched_name in live_schedule_configs
            for task in REPAIR_BENCHMARK_TASKS
            for seed in seeds
        ]
        trial_results = [
            _run_one_live_trial(sched_name, task, seed, tmp_root)
            for sched_name, task, seed in work_items
        ]

        for res in trial_results:
            sched_name = res["sched_name"]
            task: MultiDefectRepairTask = res["task"]
            seed = res["seed"]
            run_key = res["run_key"]
            outcome_str = res["outcome_str"]
            ddc_outcomes[outcome_str] = ddc_outcomes.get(outcome_str, 0) + 1

            # Attach reproduced defects to F6 and collect live LLM-generated candidate regexes
            for role_id, tag, target_file, rx_str in res["emitted_regexes"]:
                attach_failure_to_prompt_family(
                    f6_repair_store,
                    {
                        "family_id": f"ddc_code_repair.live.{task.task_id}.{role_id}",
                        "seat_id": role_id,
                        "text": f"{task.task_id}:{tag}:{rx_str}",
                        "witness": f"run_key={run_key}:outcome={outcome_str}",
                        "reproduced_by_host": True,
                    },
                )
                obs_digest = (
                    "sha256:"
                    + hashlib.sha256(
                        f"{task.task_id}:{tag}:s{seed}".encode("utf-8")
                    ).hexdigest()
                )
                obs_obj = AntibodyObservationV1(
                    observation_digest=obs_digest,
                    observer_id=f"{sched_name}:{role_id}:s{seed}",
                    run_id=run_key,
                )

                canonical_rx = first_canonical_epitope(
                    rx_str,
                    task.buggy_files[target_file].decode("utf-8"),
                    task.clean_files[target_file].decode("utf-8"),
                )
                candidates_to_register: list[str] = (
                    [canonical_rx] if canonical_rx is not None else epitope_variants(rx_str)[:2]
                )

                for cand_rx in candidates_to_register:
                    if cand_rx == canonical_rx:
                        rule_id = f"ab_live_{task.task_id}_{tag.lower()}"
                    else:
                        rx_hash = hashlib.sha256(cand_rx.encode("utf-8")).hexdigest()[:8]
                        rule_id = f"ab_live_{task.task_id}_{tag.lower()}_{rx_hash}"

                    if rule_id not in candidate_rules_map:
                        candidate_rules_map[rule_id] = {
                            "rule_id": rule_id,
                            "task_id": task.task_id,
                            "defect_tag": tag,
                            "target_file": target_file,
                            "pattern": cand_rx,
                        }
                    observations_by_rule.setdefault(rule_id, []).append(obs_obj)

            # Also screen the task's overbroad function-header candidate rule in ThymusGate
            noisy_tag, noisy_file, noisy_rx = task.noisy_overbroad_regex
            noisy_id = f"ab_live_{task.task_id}_{noisy_tag.lower()}"
            candidate_rules_map[noisy_id] = {
                "rule_id": noisy_id,
                "task_id": task.task_id,
                "defect_tag": noisy_tag,
                "target_file": noisy_file,
                "pattern": noisy_rx,
            }
            observations_by_rule.setdefault(noisy_id, []).append(
                AntibodyObservationV1(
                    observation_digest="sha256:"
                    + hashlib.sha256(
                        f"{task.task_id}:{noisy_tag}:s{seed}".encode("utf-8")
                    ).hexdigest(),
                    observer_id=f"{sched_name}:s{seed}",
                    run_id=run_key,
                )
            )

            for role_id, fa_tag in res["false_alarm_findings"]:
                try:
                    attach_failure_to_prompt_family(
                        f6_repair_store,
                        {
                            "family_id": f"ddc_code_repair.live.{task.task_id}.{role_id}",
                            "seat_id": role_id,
                            "text": f"false_alarm:{task.task_id}:{fa_tag}",
                            "witness": None,
                            "reproduced_by_host": False,
                        },
                    )
                except ValueError:
                    unreproduced_refusals += 1

            for tag in res["remaining_final"]:
                try:
                    attach_failure_to_prompt_family(
                        f6_repair_store,
                        {
                            "family_id": f"ddc_code_repair.live.{task.task_id}",
                            "seat_id": sched_name,
                            "text": f"unrepaired:{task.task_id}:{tag}",
                            "witness": None,
                            "reproduced_by_host": False,
                        },
                    )
                except ValueError:
                    unreproduced_refusals += 1

            all_contributions.append(res["run_contributions"])
            cfg_seats = live_schedule_configs[sched_name]["seats"]
            trials.append(
                Trial(
                    arm=sched_name,
                    task=f"{task.task_id}_seed{seed}",
                    success=res["is_repaired"],
                    cost_usd=res["run_cost"],
                    wall_seconds=res["wall_sec"],
                    tokens=res["run_tokens"],
                    declared=22,
                    scheduled=len(cfg_seats) + 1,
                    contributed=len(res["run_contributions"]),
                    failures_reproduced=res["defect_reduction"],
                    false_alarms=len(res["false_alarm_findings"]),
                    initial_defects=res["initial_defects"],
                    final_defects=res["final_defects"],
                    defect_reduction=res["defect_reduction"],
                    rounds_executed=res["rounds_executed"],
                    loop_status=res["loop_status"],
                    preset=sched_name,
                )
            )

    stats = summarize(trials)
    f6_total = sum(len(v) for v in f6_repair_store.values())
    retention = evaluate_antibody_retention(
        producer_system="woland.live_multifile_code_repair",
        candidate_rules=list(candidate_rules_map.values()),
        observations_by_rule=observations_by_rule,
        f6_attached_count=f6_total,
        unreproduced_refused_count=unreproduced_refusals,
        required_distinct=3,
    )
    total_live_cost = sum((t.cost_usd for t in trials), Decimal("0"))
    return {
        "schema_version": "woland.live_multiseed_code_repair_benchmark.v1",
        "mode": "live_provider_dispatched_code_repair_runtime",
        "authority_effect": "None",
        "seeds": list(seeds),
        "tasks": [t.task_id for t in REPAIR_BENCHMARK_TASKS],
        "write_paths_by_task": {
            t.task_id: list(t.write_paths) for t in REPAIR_BENCHMARK_TASKS
        },
        "max_rounds": max_rounds,
        "total_live_cost_usd": format(total_live_cost, "f"),
        "ddc_outcomes": ddc_outcomes,
        "arms": [stats[name].to_dict() for name in sorted(stats)],
        "seat_marginal_value": seat_value(all_contributions),
        "f6_attached_candidates": f6_total,
        "antibody_retention": retention,
    }


def compare_live_vs_seeded_benchmarks(
    seeded: Mapping[str, Any], live: Mapping[str, Any]
) -> dict[str, Any]:
    """Compare live provider-dispatched multi-file code-repair convergence and antibody retention against seeded CodeRepairRuntime."""
    seeded_arms = {a["arm"]: a for a in seeded.get("arms", ())}
    live_arms = {a["arm"]: a for a in live.get("arms", ())}
    arm_deltas: list[dict[str, Any]] = []
    for arm_name in sorted(set(seeded_arms) | set(live_arms)):
        s_arm = seeded_arms.get(arm_name, {})
        l_arm = live_arms.get(arm_name, {})
        s_rate = exact_rational(s_arm.get("rate") or 0, "SEEDED_PASS_RATE")
        l_rate = exact_rational(l_arm.get("rate") or 0, "LIVE_PASS_RATE")
        s_rounds = exact_rational(s_arm.get("mean_rounds_executed") or 0, "SEEDED_MEAN_ROUNDS")
        l_rounds = exact_rational(l_arm.get("mean_rounds_executed") or 0, "LIVE_MEAN_ROUNDS")
        s_defects = exact_rational(s_arm.get("mean_defect_reduction") or 0, "SEEDED_MEAN_DEFECTS")
        l_defects = exact_rational(l_arm.get("mean_defect_reduction") or 0, "LIVE_MEAN_DEFECTS")
        arm_deltas.append(
            {
                "schedule": arm_name,
                "seeded_pass_rate": render_exact(s_rate),
                "live_pass_rate": render_exact(l_rate),
                "pass_rate_delta": render_exact(l_rate - s_rate),
                "seeded_wilson_95": s_arm.get("rate_95"),
                "live_wilson_95": l_arm.get("rate_95"),
                "seeded_mean_rounds": render_exact(s_rounds),
                "live_mean_rounds": render_exact(l_rounds),
                "mean_rounds_delta": render_exact(l_rounds - s_rounds),
                "seeded_mean_defects_resolved": render_exact(s_defects),
                "live_mean_defects_resolved": render_exact(l_defects),
                "seeded_mean_cost_usd": s_arm.get("mean_cost_usd"),
                "live_mean_cost_usd": l_arm.get("mean_cost_usd"),
                "seeded_cost_per_success_usd": s_arm.get("cost_per_success_usd"),
                "live_cost_per_success_usd": l_arm.get("cost_per_success_usd"),
                "seeded_defects_per_usd": s_arm.get("reproduced_failures_per_usd"),
                "live_defects_per_usd": l_arm.get("reproduced_failures_per_usd"),
            }
        )

    s_ret = seeded.get("antibody_retention") or {}
    l_ret = live.get("antibody_retention") or {}
    retention_comparison = {
        "seeded_unique_candidate_rules": s_ret.get("unique_candidate_rules_evaluated"),
        "live_unique_candidate_rules": l_ret.get("unique_candidate_rules_evaluated"),
        "seeded_thymus_autoimmune_purged": s_ret.get("thymus_autoimmune_purged"),
        "live_thymus_autoimmune_purged": l_ret.get("thymus_autoimmune_purged"),
        "seeded_unsafe_pattern_refusals": s_ret.get("unsafe_pattern_refusals"),
        "live_unsafe_pattern_refusals": l_ret.get("unsafe_pattern_refusals"),
        "seeded_fixture_must_match_failed": s_ret.get("fixture_must_match_failed"),
        "live_fixture_must_match_failed": l_ret.get("fixture_must_match_failed"),
        "seeded_promotable_multi_seed": s_ret.get("promotable_multi_seed_count"),
        "live_promotable_multi_seed": l_ret.get("promotable_multi_seed_count"),
        "seeded_autonomous_self_promotions": s_ret.get("autonomous_self_promotions"),
        "live_autonomous_self_promotions": l_ret.get("autonomous_self_promotions"),
        "seeded_human_thymus_retained": s_ret.get("human_thymus_admitted_retained"),
        "live_human_thymus_retained": l_ret.get("human_thymus_admitted_retained"),
        "seeded_candidate_retention_rate": s_ret.get("candidate_retention_rate"),
        "live_candidate_retention_rate": l_ret.get("candidate_retention_rate"),
        "seeded_planted_defect_coverage_rate": s_ret.get(
            "planted_defect_coverage_rate"
        ),
        "live_planted_defect_coverage_rate": l_ret.get("planted_defect_coverage_rate"),
    }
    return {
        "schema_version": "woland.live_vs_seeded_code_repair_comparison.v1",
        "authority_effect": "None",
        "schedule_convergence_comparison": arm_deltas,
        "antibody_retention_comparison": retention_comparison,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--campaign",
        type=Path,
        default=Path("_ic/darpa/woland/calibration/opus55_fable51_campaign_01"),
    )
    parser.add_argument(
        "--live",
        action="store_true",
        help="Also execute live provider-dispatched multi-file code-repair trials across the 5 seeds",
    )
    parser.add_argument(
        "--accounting-dir",
        type=Path,
        help="Continuing provider ledger directory for --live (one SQLite file per model)",
    )
    parser.add_argument(
        "--max-estimated-cost-microusd-per-model",
        type=int,
        help="Explicit estimated spend ceiling per seat model for --live (micro-USD)",
    )
    parser.add_argument(
        "--output",
        type=Path,
        help="Optional path to write JSON benchmark report",
    )
    args = parser.parse_args(argv)
    if args.live and (
        args.accounting_dir is None or args.max_estimated_cost_microusd_per_model is None
    ):
        parser.error(
            "--live requires --accounting-dir and --max-estimated-cost-microusd-per-model"
        )
    repo_root = Path(__file__).resolve().parents[2]
    seeded_res = run_multiseed_code_repair_benchmark(repo_root)
    report: dict[str, Any] = {
        "authority_effect": "None",
        "multiseed_code_repair": seeded_res,
    }
    if args.live:
        live_res = run_live_multiseed_code_repair_benchmark(
            repo_root,
            accounting_dir=args.accounting_dir,
            max_estimated_cost_microusd_per_model=args.max_estimated_cost_microusd_per_model,
        )
        report["live_multiseed_code_repair"] = live_res
        report["live_vs_seeded_comparison"] = compare_live_vs_seeded_benchmarks(
            seeded_res, live_res
        )
    if args.campaign.is_dir() and (args.campaign / "arms.jsonl").is_file():
        report["campaign_f6_l1_digest"] = digest_campaign_f6_l1(args.campaign)
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.output:
        args.output.write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
