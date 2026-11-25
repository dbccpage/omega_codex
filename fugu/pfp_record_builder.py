"""Build single combined Markdown records (prompt, response, operads, JSON) in experiments/pfp/pfp_data/."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

import yaml

FUGU_DIR = Path(__file__).resolve().parent
REPO_ROOT = FUGU_DIR.parent
DEFAULT_PFP_DATA_DIR = REPO_ROOT / "experiments" / "pfp" / "pfp_data"
SCHEMA_VERSION = "fugu.pfp-combined-record.v1"

DIRECT_PROMPT_LINEAGE: dict[str, dict[str, Any]] = {
    "prompt_1": {
        "prompt_id": "PROMPT_1",
        "generation_id": 0,
        "family_name": "triangle_copy_family",
        "parents": [],
        "mutation_kind": "root_direct_prompt",
        "downstream_packets": ["SEED_01_LOCAL_N2_MARGINALS"],
    },
    "prompt_1a": {
        "prompt_id": "PROMPT_1A",
        "generation_id": 1,
        "family_name": "triangle_copy_family",
        "parents": ["PROMPT_1"],
        "mutation_kind": "scoped_subproblem_table",
        "downstream_packets": [],
    },
    "retry_1": {
        "prompt_id": "RETRY_1",
        "generation_id": 1,
        "family_name": "triangle_copy_family",
        "parents": ["PROMPT_1"],
        "mutation_kind": "bounded_qutrit_retry",
        "downstream_packets": [],
    },
    "prompt_2": {
        "prompt_id": "PROMPT_2",
        "generation_id": 0,
        "family_name": "register_cut_decoder_family",
        "parents": [],
        "mutation_kind": "root_direct_prompt",
        "downstream_packets": [],
    },
    "prompt_3": {
        "prompt_id": "PROMPT_3",
        "generation_id": 0,
        "family_name": "ghz_bell_receipt_family",
        "parents": [],
        "mutation_kind": "root_direct_prompt",
        "downstream_packets": [],
    },
    "prompt_3a": {
        "prompt_id": "PROMPT_3A",
        "generation_id": 1,
        "family_name": "ghz_bell_receipt_family",
        "parents": ["PROMPT_3"],
        "mutation_kind": "scoped_bell_axis_subproblem",
        "downstream_packets": [],
    },
    "retry_3": {
        "prompt_id": "RETRY_3",
        "generation_id": 1,
        "family_name": "ghz_bell_receipt_family",
        "parents": ["PROMPT_3"],
        "mutation_kind": "bounded_ghz_dial_retry",
        "downstream_packets": [],
    },
    "prompt_4": {
        "prompt_id": "PROMPT_4",
        "generation_id": 0,
        "family_name": "chalmers_phenomenal_boundary_family",
        "parents": [],
        "mutation_kind": "root_direct_prompt",
        "downstream_packets": ["CHALMERS_STALK_ADVERSARY"],
    },
    "owe_200": {
        "prompt_id": "OWE_200",
        "generation_id": 0,
        "family_name": "owe200_fork_soundness_family",
        "parents": [],
        "mutation_kind": "root_direct_prompt",
        "downstream_packets": ["OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS"],
    },
}


def _rel_path(path: Path, repo_root: Path) -> str:
    resolved_path = path.resolve()
    resolved_root = repo_root.resolve()
    try:
        return resolved_path.relative_to(resolved_root).as_posix()
    except ValueError:
        return path.as_posix()


def load_packet_index(repo_root: Path = REPO_ROOT) -> dict[str, tuple[str, dict[str, Any]]]:
    """Load YAML packets from fugu/packets, experiments/pfp/pfp_data, and experiments/chalmers/packets indexed by packet_id."""
    index: dict[str, tuple[str, dict[str, Any]]] = {}
    packet_dirs = (
        repo_root / "fugu" / "packets",
        repo_root / "experiments" / "pfp" / "pfp_data",
        repo_root / "experiments" / "chalmers" / "packets",
    )
    for directory in packet_dirs:
        if not directory.is_dir():
            continue
        for yaml_path in sorted(directory.glob("*.yaml")):
            data = yaml.safe_load(yaml_path.read_text(encoding="utf-8"))
            if isinstance(data, dict) and data.get("packet_id"):
                index[str(data["packet_id"])] = (_rel_path(yaml_path, repo_root), data)
    return index


def _parse_licensed_operators_from_system(system_prompt: str) -> list[str]:
    match = re.search(
        r"(?:^|\n)Licensed Operators:\n(.*?)(?:\n\nAntibody Injections|\Z)",
        system_prompt,
        re.DOTALL,
    )
    if not match:
        return []
    return [line[2:].strip() for line in match.group(1).splitlines() if line.startswith("- ")]


def _parse_antibodies_from_system(system_prompt: str) -> list[dict[str, str] | str]:
    match = re.search(
        r"(?:^|\n)Antibody Injections[^\n]*:\n(.*)\Z",
        system_prompt,
        re.DOTALL,
    )
    if not match:
        return []
    entries: list[dict[str, str] | str] = []
    for raw_line in match.group(1).splitlines():
        line = raw_line.strip()
        if not line.startswith("- "):
            continue
        body = line[2:].strip()
        ab_match = re.fullmatch(r"\[([^\]]+)\]\s*(.+)", body)
        if ab_match:
            entries.append({"id": ab_match.group(1), "rule": ab_match.group(2)})
        else:
            entries.append(body)
    return entries


def _parse_operad_layers_from_user(user_prompt: str) -> dict[str, Any] | None:
    match = re.search(
        r"(?:^|\n)Operad Wireframe Layers:\n(.*?)(?:\n\nSeed Task:|\Z)",
        user_prompt,
        re.DOTALL,
    )
    if not match:
        return None
    loaded = yaml.safe_load(match.group(1))
    return loaded if isinstance(loaded, dict) else None


def extract_symbol_game_operads(
    rendered_prompt: dict[str, Any],
    parsed_response: dict[str, Any] | None,
    *,
    packet: dict[str, Any] | None = None,
    packet_index: dict[str, tuple[str, dict[str, Any]]] | None = None,
) -> dict[str, Any]:
    """Extract declared and executed operad data for a Symbol-Game run."""
    packet_id = str(rendered_prompt.get("packet_id") or "")
    source_packet_yaml: str | None = None
    pkt = packet
    if packet_index and packet_id in packet_index:
        source_packet_yaml, indexed_pkt = packet_index[packet_id]
        if pkt is None:
            pkt = indexed_pkt

    system_prompt = str(rendered_prompt.get("system_prompt") or "")
    user_prompt = str(rendered_prompt.get("user_prompt") or "")
    schema_name = (rendered_prompt.get("response_schema") or {}).get("name")

    if pkt is not None:
        licensed_operators = list(pkt.get("licensed_operators") or [])
        operad_layers = pkt.get("operad_layers")
        antibody_injections = list(pkt.get("antibody_injections") or [])
        template = pkt.get("template") or schema_name
    else:
        licensed_operators = _parse_licensed_operators_from_system(system_prompt)
        operad_layers = _parse_operad_layers_from_user(user_prompt)
        antibody_injections = _parse_antibodies_from_system(system_prompt)
        template = schema_name

    mode = "operad_packet" if (operad_layers or licensed_operators) else "standard_base_packet"
    resp = parsed_response if isinstance(parsed_response, dict) else {}

    return {
        "mode": mode,
        "source_packet_yaml": source_packet_yaml,
        "template": template,
        "licensed_operators": licensed_operators,
        "operad_layers": operad_layers,
        "antibody_injections": antibody_injections,
        "operators_used": list(resp.get("operators_used") or []),
        "intermediate_bindings": list(resp.get("intermediate_bindings") or []),
        "congruence_checks": list(resp.get("congruence_checks") or []),
        "invariant_witnesses": list(resp.get("invariant_witnesses") or []),
        "candidate_antibodies_mined": list(resp.get("candidate_antibodies_mined") or []),
    }


def _determine_run_status(
    parsed_response: dict[str, Any] | None,
    receipt: dict[str, Any] | None,
) -> str:
    if parsed_response is not None:
        if receipt:
            return str(receipt.get("status") or receipt.get("finish_reason") or "completed")
        return "completed"
    if receipt:
        if receipt.get("status"):
            return str(receipt["status"])
        if receipt.get("schema_json_parsed") is False:
            return "JSON_DECODE_ERROR"
        if receipt.get("finish_reason"):
            return str(receipt["finish_reason"])
    return "NO_RESPONSE"


def build_symbol_game_record(
    run_dir: Path,
    *,
    packet: dict[str, Any] | None = None,
    packet_index: dict[str, tuple[str, dict[str, Any]]] | None = None,
    repo_root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Assemble a lossless combined record dict from a fugu/runs/<name>/ directory."""
    rendered_path = run_dir / "rendered_prompt.json"
    rendered_prompt = json.loads(rendered_path.read_text(encoding="utf-8"))

    prompt_id = str(rendered_prompt["packet_id"])
    lineage = dict(rendered_prompt.get("lineage") or {})
    if "generation_id" not in lineage or not isinstance(lineage["generation_id"], int):
        raise ValueError(f"Missing integer lineage.generation_id in {rendered_path}")
    generation_id = int(lineage["generation_id"])

    raw_path = run_dir / "raw_output.txt"
    resp_path = run_dir / "response.json"
    receipt_path = run_dir / "receipt.json"
    candidate_path = run_dir / "Candidate.lean"

    raw_output = raw_path.read_text(encoding="utf-8") if raw_path.is_file() else None
    parsed_response = json.loads(resp_path.read_text(encoding="utf-8")) if resp_path.is_file() else None
    receipt = json.loads(receipt_path.read_text(encoding="utf-8")) if receipt_path.is_file() else None
    candidate_lean = candidate_path.read_text(encoding="utf-8") if candidate_path.is_file() else None

    host_verifications: dict[str, Any] = {}
    for host_path in sorted(run_dir.glob("host_*.json")):
        host_verifications[host_path.name] = json.loads(host_path.read_text(encoding="utf-8"))

    source_files = [_rel_path(p, repo_root) for p in sorted(run_dir.iterdir()) if p.is_file()]
    operads = extract_symbol_game_operads(
        rendered_prompt,
        parsed_response,
        packet=packet,
        packet_index=packet_index,
    )
    status = _determine_run_status(parsed_response, receipt)

    return {
        "schema_version": SCHEMA_VERSION,
        "authority_effect": "None",
        "record_id": run_dir.name,
        "record_kind": "symbol_game_run",
        "generation_id": generation_id,
        "prompt_id": prompt_id,
        "lineage": lineage,
        "source_files": source_files,
        "operads": operads,
        "prompt": {
            "packet_id": prompt_id,
            "system_prompt": rendered_prompt.get("system_prompt", ""),
            "user_prompt": rendered_prompt.get("user_prompt", ""),
            "response_schema": rendered_prompt.get("response_schema"),
        },
        "response": {
            "status": status,
            "parsed": parsed_response,
            "raw_output": raw_output,
            "candidate_lean": candidate_lean,
        },
        "receipt": receipt,
        "host_verifications": host_verifications,
    }


def build_direct_record(
    record_id: str,
    prompt_text: str,
    response_text: str | None,
    receipt: dict[str, Any] | None,
    *,
    prompt_id: str | None = None,
    generation_id: int | None = None,
    family_name: str | None = None,
    system_prompt: str | None = None,
    source_files: list[str] | None = None,
) -> dict[str, Any]:
    """Assemble a combined record dict for a direct fugu/prompts + fugu/responses item."""
    defaults = DIRECT_PROMPT_LINEAGE.get(record_id, {})
    resolved_prompt_id = prompt_id or str(defaults.get("prompt_id") or record_id.upper())
    resolved_generation_id = (
        generation_id if generation_id is not None else int(defaults.get("generation_id", 0))
    )
    resolved_family = family_name or str(defaults.get("family_name") or "direct_responses")
    parents = list(defaults.get("parents") or [])
    mutation_kind = str(defaults.get("mutation_kind") or "direct_prompt")
    downstream_packets = list(defaults.get("downstream_packets") or [])

    if receipt and receipt.get("status"):
        status = str(receipt["status"])
    elif response_text is not None:
        status = "completed"
    else:
        status = "NO_RESPONSE"

    return {
        "schema_version": SCHEMA_VERSION,
        "authority_effect": "None",
        "record_id": record_id,
        "record_kind": "direct_response",
        "generation_id": resolved_generation_id,
        "prompt_id": resolved_prompt_id,
        "lineage": {
            "family_name": resolved_family,
            "generation_id": resolved_generation_id,
            "parents": parents,
            "mutation_kind": mutation_kind,
            "downstream_packets": downstream_packets,
        },
        "source_files": list(source_files or []),
        "operads": {
            "mode": "direct_markdown_prompt",
            "source_packet_yaml": None,
            "template": None,
            "licensed_operators": [],
            "operad_layers": None,
            "antibody_injections": [],
            "operators_used": [],
            "intermediate_bindings": [],
            "congruence_checks": [],
            "invariant_witnesses": [],
            "candidate_antibodies_mined": [],
            "downstream_packets": downstream_packets,
            "notes": (
                "Direct Markdown prompt via /v1/responses; no formal YAML operad packet "
                "attached to this prompt."
            ),
        },
        "prompt": {
            "packet_id": resolved_prompt_id,
            "system_prompt": system_prompt,
            "user_prompt": prompt_text,
            "response_schema": None,
        },
        "response": {
            "status": status,
            "markdown": response_text,
        },
        "receipt": receipt,
        "host_verifications": {},
    }


def _choose_fence(text: str, min_len: int = 4) -> str:
    runs = re.findall(r"`+", text)
    longest = max((len(run) for run in runs), default=0)
    return "`" * max(min_len, longest + 1)


def _format_cell(val: Any) -> str:
    text = str(val) if val is not None else "—"
    return text.replace("|", "\\|").replace("\n", " ")


def render_combined_markdown(record: dict[str, Any]) -> str:
    """Render one combined Markdown document containing metadata, operads, prompt, response, and JSON."""
    lineage = record.get("lineage") or {}
    receipt = record.get("receipt") or {}
    operads = record.get("operads") or {}
    prompt = record.get("prompt") or {}
    response = record.get("response") or {}
    host_verifications = record.get("host_verifications") or {}

    frontmatter = {
        "schema_version": record["schema_version"],
        "authority_effect": record["authority_effect"],
        "record_id": record["record_id"],
        "record_kind": record["record_kind"],
        "prompt_id": record["prompt_id"],
        "generation_id": record["generation_id"],
        "family_name": lineage.get("family_name"),
        "parents": lineage.get("parents", []),
        "provider": receipt.get("provider"),
        "model": receipt.get("model") or receipt.get("requested_model"),
        "status": response.get("status"),
    }
    fm_yaml = yaml.safe_dump(frontmatter, sort_keys=False, allow_unicode=True).strip()

    lines: list[str] = [
        "---",
        fm_yaml,
        "---",
        "",
        f"# {record['record_id']}",
        "",
        "| Field | Value |",
        "|---|---|",
        f"| `generation_id` | `{record['generation_id']}` |",
        f"| `prompt_id` | `{record['prompt_id']}` |",
        f"| `family_name` | `{_format_cell(lineage.get('family_name'))}` |",
        f"| `parents` | `{_format_cell(lineage.get('parents', []))}` |",
        f"| `record_kind` | `{record['record_kind']}` |",
        f"| `provider` | `{_format_cell(receipt.get('provider'))}` |",
        f"| `model` | `{_format_cell(receipt.get('model') or receipt.get('requested_model'))}` |",
        f"| `status` | `{_format_cell(response.get('status'))}` |",
        f"| `source_files` | `{_format_cell(', '.join(record.get('source_files') or []))}` |",
        "",
        "## Operads",
        "",
        f"- **Mode:** `{operads.get('mode')}`",
    ]
    if operads.get("source_packet_yaml"):
        lines.append(f"- **Source Packet:** `{operads['source_packet_yaml']}`")
    if operads.get("template"):
        lines.append(f"- **Template:** `{operads['template']}`")
    if operads.get("downstream_packets"):
        lines.append(f"- **Downstream Packets:** `{operads['downstream_packets']}`")
    if operads.get("notes"):
        lines.append(f"- **Notes:** {operads['notes']}")

    licensed_ops = operads.get("licensed_operators") or []
    if licensed_ops:
        lines.extend(["", "### Licensed Operators", ""])
        for op in licensed_ops:
            lines.append(f"- {op}")

    if operads.get("operad_layers"):
        layers_yaml = yaml.safe_dump(operads["operad_layers"], sort_keys=False, allow_unicode=True).strip()
        fence = _choose_fence(layers_yaml, min_len=3)
        lines.extend(["", "### Operad Wireframe Layers", "", f"{fence}yaml", layers_yaml, fence])

    antibodies = operads.get("antibody_injections") or []
    if antibodies:
        lines.extend(["", "### Antibody Injections", ""])
        for ab in antibodies:
            if isinstance(ab, dict):
                lines.append(f"- `[{ab.get('id', 'AB')}]` {ab.get('rule', ab.get('description', ''))}")
            else:
                lines.append(f"- {ab}")

    ops_used = operads.get("operators_used") or []
    if ops_used:
        lines.extend(["", "### Operators Used", ""])
        for op in ops_used:
            lines.append(f"- `{op}`")

    bindings = operads.get("intermediate_bindings") or []
    if bindings:
        lines.extend(["", "### Intermediate Bindings", ""])
        for b in bindings:
            if isinstance(b, dict):
                key = b.get("slot_id") or b.get("symbol") or "binding"
                colour = f" ({b['colour']})" if b.get("colour") else ""
                lines.append(f"- **`{key}`{colour}:** {b.get('expression', '')}")

    checks = operads.get("congruence_checks") or operads.get("invariant_witnesses") or []
    if checks:
        lines.extend(["", "### Congruence / Invariant Checks", ""])
        for chk in checks:
            if isinstance(chk, dict):
                cid = chk.get("ideal_id") or chk.get("check_id") or "check"
                lines.append(
                    f"- **`{cid}`** [`{chk.get('verdict')}`]: `{chk.get('lhs')}` == `{chk.get('rhs')}`"
                )

    mined = operads.get("candidate_antibodies_mined") or []
    if mined:
        lines.extend(["", "### Candidate Antibodies Mined", ""])
        for item in mined:
            lines.append(f"- {item}")

    lines.extend(["", "## Prompt", ""])
    if prompt.get("system_prompt"):
        sys_txt = str(prompt["system_prompt"]).strip()
        fence = _choose_fence(sys_txt, min_len=4)
        lines.extend(["### System Prompt", "", f"{fence}text", sys_txt, fence, ""])

    user_txt = str(prompt.get("user_prompt") or "").strip()
    user_fence = _choose_fence(user_txt, min_len=4)
    lines.extend(["### User Prompt", "", f"{user_fence}text", user_txt, user_fence])

    lines.extend(["", "## Response", ""])
    lines.append(f"- **Status:** `{response.get('status')}`")
    lines.append("")

    if record["record_kind"] == "direct_response":
        md_body = response.get("markdown")
        if md_body is not None and md_body.strip():
            lines.append(md_body.strip())
        else:
            lines.append("_No response recorded._")
    else:
        parsed = response.get("parsed")
        if isinstance(parsed, dict):
            if parsed.get("status"):
                lines.append(f"- **Verdict Status:** `{parsed['status']}`")
            sg = parsed.get("self_grade")
            if isinstance(sg, dict):
                lines.append(f"- **Evidence Level:** `{sg.get('evidence_level')}`")
                if sg.get("narrowest_defensible_claim"):
                    lines.append(f"- **Narrowest Defensible Claim:** {sg['narrowest_defensible_claim']}")
            if parsed.get("terminal_witness"):
                lines.extend(["", "### Terminal Witness", "", str(parsed["terminal_witness"]).strip()])
            if parsed.get("first_omitted_judgment"):
                lines.extend(["", f"- **First Omitted Judgment:** {parsed['first_omitted_judgment']}"])
            lean_code = response.get("candidate_lean") or parsed.get("lean_code")
            if lean_code:
                lean_fence = _choose_fence(str(lean_code), min_len=4)
                lines.extend(["", "### Lean Code", "", f"{lean_fence}lean", str(lean_code).rstrip(), lean_fence])
        elif response.get("raw_output"):
            raw_txt = str(response["raw_output"]).strip()
            raw_fence = _choose_fence(raw_txt, min_len=4)
            lines.extend(["### Raw Output", "", f"{raw_fence}text", raw_txt, raw_fence])
        else:
            lines.append("_No response recorded._")

    if host_verifications:
        lines.extend(["", "## Host Verifications", ""])
        for hname, hdata in host_verifications.items():
            hstatus = hdata.get("status") or (
                "PASS" if hdata.get("matches_joint_benchmark_9_plus_3sqrt2_over_16") else "RECORDED"
            )
            lines.append(f"- `{hname}`: `{hstatus}`")

    json_text = json.dumps(record, indent=2, ensure_ascii=False)
    json_fence = _choose_fence(json_text, min_len=4)
    lines.extend(
        [
            "",
            "## Complete Record JSON",
            "",
            "<!-- PFP_RECORD_JSON_START -->",
            f"{json_fence}json",
            json_text,
            json_fence,
            "<!-- PFP_RECORD_JSON_END -->",
            "",
        ]
    )
    return "\n".join(lines)


def extract_record_json(md_text: str) -> dict[str, Any]:
    """Extract and parse the embedded JSON payload from a combined PFP Markdown document."""
    start_marker = "<!-- PFP_RECORD_JSON_START -->"
    end_marker = "<!-- PFP_RECORD_JSON_END -->"
    start_idx = md_text.rfind(start_marker)
    end_idx = md_text.rfind(end_marker)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        raise ValueError("Missing PFP_RECORD_JSON markers in Markdown document.")
    block = md_text[start_idx + len(start_marker) : end_idx].strip()
    fence_lines = block.splitlines()
    if len(fence_lines) < 3 or not fence_lines[0].startswith("```") or not fence_lines[-1].startswith("```"):
        raise ValueError("Malformed fenced JSON block between PFP_RECORD_JSON markers.")
    payload = "\n".join(fence_lines[1:-1])
    parsed = json.loads(payload)
    if not isinstance(parsed, dict):
        raise ValueError("Embedded PFP record JSON must be an object.")
    return parsed


def write_combined_record(record: dict[str, Any], out_path: Path) -> Path:
    """Render, verify round-trip JSON fidelity, and write one combined Markdown file."""
    rendered = render_combined_markdown(record)
    if extract_record_json(rendered) != record:
        raise ValueError(f"Round-trip JSON verification failed for {out_path}")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(rendered)
    return out_path


def export_all(
    fugu_dir: Path = FUGU_DIR,
    out_dir: Path = DEFAULT_PFP_DATA_DIR,
    repo_root: Path = REPO_ROOT,
) -> list[Path]:
    """Export all runs in fugu/runs/ and direct prompt/response pairs in fugu/prompts/."""
    packet_index = load_packet_index(repo_root)
    written: list[Path] = []
    seen_ids: set[str] = set()

    runs_dir = fugu_dir / "runs"
    if runs_dir.is_dir():
        for run_dir in sorted(p for p in runs_dir.iterdir() if p.is_dir()):
            record = build_symbol_game_record(
                run_dir,
                packet_index=packet_index,
                repo_root=repo_root,
            )
            rid = record["record_id"]
            if rid in seen_ids:
                raise ValueError(f"Duplicate record_id: {rid}")
            seen_ids.add(rid)
            written.append(write_combined_record(record, out_dir / f"{rid}.md"))

    prompts_dir = fugu_dir / "prompts"
    responses_dir = fugu_dir / "responses"
    if prompts_dir.is_dir():
        for prompt_path in sorted(prompts_dir.glob("*.md")):
            stem = prompt_path.stem
            if stem in seen_ids:
                raise ValueError(f"Duplicate record_id across runs and prompts: {stem}")
            seen_ids.add(stem)
            prompt_text = prompt_path.read_text(encoding="utf-8")
            resp_path = responses_dir / f"{stem}_response.md"
            receipt_path = responses_dir / f"{stem}_receipt.json"
            response_text = resp_path.read_text(encoding="utf-8") if resp_path.is_file() else None
            receipt = json.loads(receipt_path.read_text(encoding="utf-8")) if receipt_path.is_file() else None
            src_files = [_rel_path(prompt_path, repo_root)]
            if resp_path.is_file():
                src_files.append(_rel_path(resp_path, repo_root))
            if receipt_path.is_file():
                src_files.append(_rel_path(receipt_path, repo_root))
            record = build_direct_record(
                stem,
                prompt_text,
                response_text,
                receipt,
                source_files=src_files,
            )
            written.append(write_combined_record(record, out_dir / f"{stem}.md"))

    return written


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Export combined prompt+response+operads+JSON Markdown files."
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=DEFAULT_PFP_DATA_DIR,
        help=f"Output directory (default: {DEFAULT_PFP_DATA_DIR}).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    written = export_all(out_dir=args.out_dir)
    print(f"Exported {len(written)} combined PFP Markdown records to {args.out_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
