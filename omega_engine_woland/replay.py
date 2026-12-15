"""Deterministic Offline Replay Verifier for Woland Critique Bouts.

Verifies:
1. Every input prompt, model reply, candidate edit, diff, and oracle receipt matches its SHA-256 digest.
2. Candidate patch diffs accurately reproduce the candidate code from the base file.
3. Each retained oracle receipt matches its manifest digest and names the candidate, checker,
   task (run key and base file) and verdict the manifest records.
4. A fresh run of the External Diff Oracle agrees with the retained verdict; this is checked
   separately from (3), so altered evidence and a changed checker refuse with different codes.
5. Each cemetery headstone binds the candidate, run, round, cause of death and the retained
   oracle receipt digest; a killed status must agree with a REJECTED verdict.
6. The content-addressed receipt ID matches the canonical seal.

AuthorityEffect: None.
"""

from __future__ import annotations

import difflib
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from omega_engine_pfp.domain.contracts.pfp_runtime import PfpPromptTemplate, PfpTaskPrompt

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.use_cases.pfp_prompt import PreparePfpTaskTurnUseCase
from omega_engine_pfp.use_cases.pfp_proposal import CheckPfpTaskTurnUseCase
from omega_engine_woland.domain.evidence import (
    sha256_ref,
)
from omega_engine_woland.infrastructure.diff_oracle import (
    DiffOracleCandidateChecker,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.replay_evidence import (
    verify_headstone,
    verify_oracle_binding,
    verify_retained_oracle_receipt,
)
from omega_engine_woland.use_cases.multi_round_critique_service import _extract_code_block
from omega_engine_woland.use_cases.persistence import (
    content_addressed_receipt_id,
    run_tape_path,
)

_LOCUS = "omega_engine_woland.replay"


@dataclass(frozen=True)
class ReplayVerificationReportV1:
    """Evidentiary verification report confirming offline reproducibility."""

    run_key: str
    run_dir: str
    rounds_verified: int
    all_digests_matched: bool
    all_oracles_reproduced: bool
    cemetery_verified: bool
    receipt_id_verified: bool
    verified_steps: tuple[str, ...]
    authority_effect: str = "None"


def verify_bout_replay(run_dir_or_manifest: Path | str) -> Result[ReplayVerificationReportV1, Refusal]:
    """Verify an existing Woland critique bout completely offline without model dispatch."""
    target_path = Path(run_dir_or_manifest).resolve()
    if target_path.is_file() and target_path.name == "manifest.json":
        manifest_path = target_path
        run_folder = target_path.parent
    elif target_path.is_dir():
        run_folder = target_path
        manifest_path = run_folder / "manifest.json"
    else:
        return Err(Refusal(code="RUN_TARGET_NOT_FOUND", message=f"Invalid path: {target_path}", locus=_LOCUS))

    if not manifest_path.is_file():
        return Err(Refusal(code="MANIFEST_MISSING", message=f"manifest.json missing in {run_folder}", locus=_LOCUS))

    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return Err(Refusal(code="MANIFEST_CORRUPT", message=f"Failed to parse manifest: {exc}", locus=_LOCUS))

    run_key = manifest.get("run_key", run_folder.name)
    verified_steps: list[str] = []

    # 1. Verify Base File and Test File
    base_info = manifest.get("base_file", {})
    base_file = Path(base_info.get("path", ""))
    if not base_file.is_file():
        return Err(Refusal(code="BASE_FILE_MISSING", message=f"Base file not found: {base_file}", locus=_LOCUS))
    base_text = base_file.read_text(encoding="utf-8")
    actual_base_sha256 = sha256_ref(base_text.encode("utf-8"))
    if actual_base_sha256 != base_info.get("sha256"):
        return Err(Refusal(code="BASE_FILE_DIGEST_MISMATCH", message=f"Base file digest altered: {actual_base_sha256} != {base_info.get('sha256')}", locus=_LOCUS))
    verified_steps.append(f"Base file verified: {base_file.name} ({actual_base_sha256})")

    test_info = manifest.get("test_file", {})
    test_file = Path(test_info.get("path", ""))
    if not test_file.is_file():
        return Err(Refusal(code="TEST_FILE_MISSING", message=f"Test file not found: {test_file}", locus=_LOCUS))
    test_text = test_file.read_text(encoding="utf-8")
    actual_test_sha256 = sha256_ref(test_text.encode("utf-8"))
    if actual_test_sha256 != test_info.get("sha256"):
        return Err(Refusal(code="TEST_FILE_DIGEST_MISMATCH", message=f"Test file digest altered: {actual_test_sha256} != {test_info.get('sha256')}", locus=_LOCUS))
    verified_steps.append(f"Test file verified: {test_file.name} ({actual_test_sha256})")

    # 2. Verify Each Round
    rounds = manifest.get("rounds", [])
    if not rounds:
        return Err(Refusal(code="ROUNDS_EMPTY", message="Manifest declares zero rounds", locus=_LOCUS))

    oracle = DiffOracleCandidateChecker()
    carrier_ctx = {
        "base_file_path": str(base_file),
        "test_file_path": str(test_file),
        "workspace_dir": str(base_file.parent.parent),
    }

    for r_meta in rounds:
        r_idx = r_meta.get("round_index")
        cand_id = r_meta.get("candidate_id")
        round_dir = run_folder / f"round_{r_idx}"
        if not round_dir.is_dir():
            return Err(Refusal(code="ROUND_DIR_MISSING", message=f"Missing round directory: {round_dir}", locus=_LOCUS))

        # Check prompt
        prompt_file = round_dir / "input_prompt.json"
        if not prompt_file.is_file():
            return Err(Refusal(code="PROMPT_FILE_MISSING", message=f"Missing prompt in round {r_idx}", locus=_LOCUS))
        prompt_digest = sha256_ref(prompt_file.read_bytes())
        if prompt_digest != r_meta.get("input_prompt_sha256"):
            return Err(Refusal(code="PROMPT_DIGEST_MISMATCH", message=f"Prompt digest mismatch in round {r_idx}", locus=_LOCUS))

        # Check raw reply
        reply_file = round_dir / "raw_reply.json"
        if not reply_file.is_file():
            return Err(Refusal(code="REPLY_FILE_MISSING", message=f"Missing raw reply in round {r_idx}", locus=_LOCUS))
        reply_digest = sha256_ref(reply_file.read_bytes())
        if reply_digest != r_meta.get("raw_reply_sha256"):
            return Err(Refusal(code="REPLY_DIGEST_MISMATCH", message=f"Raw reply digest mismatch in round {r_idx}", locus=_LOCUS))

        # Check candidate code
        cand_file = round_dir / "candidate_edit.py"
        if not cand_file.is_file():
            return Err(Refusal(code="CANDIDATE_FILE_MISSING", message=f"Missing candidate code in round {r_idx}", locus=_LOCUS))
        cand_bytes = cand_file.read_bytes()
        cand_digest = sha256_ref(cand_bytes)
        if cand_digest != r_meta.get("candidate_code_sha256"):
            return Err(Refusal(code="CANDIDATE_DIGEST_MISMATCH", message=f"Candidate digest mismatch in round {r_idx}", locus=_LOCUS))

        # Historical bundles retain their original verification path. New bundles
        # recheck the actual model envelope, never the stored PFP verdict alone.
        prompt_data = json.loads(prompt_file.read_bytes())
        if "pfp_task" in prompt_data:
            try:
                task = PfpTaskPrompt(**prompt_data["pfp_task"])
                prepared = PreparePfpTaskTurnUseCase().execute(
                    PfpPromptTemplate(task.task_text, "[USER PROMPT]", {}), task,
                    prompt_data["pfp_attempt_id"])
                if prepared.system != prompt_data["system_prompt"] or prepared.user != prompt_data["user_prompt"]:
                    raise ValueError("prepared prompt mismatch")
                raw = json.loads(reply_file.read_bytes())["reply_text"].encode("utf-8")
                checked = CheckPfpTaskTurnUseCase().execute(task, prepared, raw)
                if not checked["schema_valid"]:
                    raise ValueError("raw reply binding mismatch")
                if _extract_code_block(checked["answer"]).encode("utf-8") != cand_bytes:
                    raise ValueError("reply/candidate mismatch")
            except (ValueError, KeyError, TypeError) as exc:
                return Err(Refusal(code="PFP_REPLAY_MISMATCH",
                    message=f"Round {r_idx}: {exc}", locus=_LOCUS))

        # Check patch diff
        diff_file = round_dir / "patch.diff"
        if not diff_file.is_file():
            return Err(Refusal(code="DIFF_FILE_MISSING", message=f"Missing patch.diff in round {r_idx}", locus=_LOCUS))
        diff_text = diff_file.read_text(encoding="utf-8")
        diff_digest = sha256_ref(diff_text.encode("utf-8"))
        if diff_digest != r_meta.get("patch_diff_sha256"):
            return Err(Refusal(code="DIFF_DIGEST_MISMATCH", message=f"Patch diff digest mismatch in round {r_idx}", locus=_LOCUS))

        # Check that diff between base and candidate matches patch.diff exactly
        recomputed_diff_lines = list(
            difflib.unified_diff(
                base_text.splitlines(keepends=True),
                cand_bytes.decode("utf-8").splitlines(keepends=True),
                fromfile=f"a/{base_file.name}",
                tofile=f"b/{base_file.name}",
            )
        )
        recomputed_diff = "".join(recomputed_diff_lines)
        if recomputed_diff != diff_text:
            return Err(Refusal(code="DIFF_REPLAY_FAILED", message=f"Recomputed diff does not match recorded diff in round {r_idx}", locus=_LOCUS))

        # Three separate checks per round:
        #   (a) retained evidence: oracle_receipt.json is present and matches its digest;
        #   (b) binding: that receipt names this candidate, checker, task and verdict;
        #   (c) fresh run: a new checker execution agrees with the retained verdict.
        retained = verify_retained_oracle_receipt(round_dir, r_idx, r_meta)
        if isinstance(retained, Err):
            return retained
        receipt, receipt_sha256 = retained.value
        verified_steps.append(f"Round {r_idx} retained oracle receipt verified ({receipt_sha256})")

        bound = verify_oracle_binding(
            receipt,
            r_idx=r_idx,
            r_meta=r_meta,
            run_key=run_key,
            cand_id=cand_id,
            cand_digest=cand_digest,
            base_digest=actual_base_sha256,
            diff_digest=diff_digest,
            checker_id=oracle.checker_id,
        )
        if isinstance(bound, Err):
            return bound
        expected_verdict = bound.value
        verified_steps.append(
            f"Round {r_idx} oracle receipt bound to {cand_id}, {oracle.checker_id}, {run_key} "
            f"and verdict {expected_verdict.value}"
        )

        recheck_res = oracle.check_candidate(
            run_key=f"replay_{run_key}",
            objective="Replay verification",
            candidate_id=cand_id,
            candidate_bytes=cand_bytes,
            carrier_context=carrier_ctx,
        )
        if recheck_res.is_err:
            return Err(recheck_res.unwrap_err())
        recheck = recheck_res.unwrap()
        if (
            recheck.candidate_id != cand_id
            or recheck.candidate_content_sha256 != cand_digest
            or recheck.checker_id != oracle.checker_id
        ):
            return Err(Refusal(
                code="ORACLE_FRESH_RUN_UNBOUND",
                message=f"Fresh checker run in round {r_idx} did not check the retained candidate",
                locus=_LOCUS,
            ))
        if recheck.verdict != expected_verdict:
            return Err(
                Refusal(
                    code="ORACLE_VERDICT_DISCREPANCY",
                    message=(
                        f"Replayed oracle verdict ({recheck.verdict.value}) "
                        f"disagrees with recorded verdict ({expected_verdict.value}) in round {r_idx}"
                    ),
                    locus=_LOCUS,
                )
            )
        verified_steps.append(f"Round {r_idx} fresh checker run agrees: {recheck.verdict.value}")

        if r_meta.get("killed"):
            buried = verify_headstone(
                run_folder,
                round_dir,
                r_idx=r_idx,
                r_meta=r_meta,
                run_key=run_key,
                cand_id=cand_id,
                cand_digest=cand_digest,
                receipt=receipt,
                receipt_sha256=receipt_sha256,
            )
            if isinstance(buried, Err):
                return buried
            verified_steps.append(f"Round {r_idx} killed candidate verified in cemetery: {buried.value}")
        else:
            verified_steps.append(f"Round {r_idx} accepted candidate verified (Oracle verdict: {recheck.verdict.value})")

    # 3. Verify Woland Receipt and Novella
    novella_file = run_folder / ("uns.md" if (run_folder / "uns.md").is_file() else "novella.md")
    summary_file = run_folder / "summary.json"
    receipt_file = run_folder / "receipt.json"
    dda_file = run_tape_path(run_folder)

    if not novella_file.is_file() or not summary_file.is_file() or not receipt_file.is_file():
        return Err(Refusal(code="WOLAND_SEAL_FILES_MISSING", message="Core Woland persistence files missing", locus=_LOCUS))

    novella_text = novella_file.read_text(encoding="utf-8")
    summary_data = json.loads(summary_file.read_text(encoding="utf-8"))
    receipt_data = json.loads(receipt_file.read_text(encoding="utf-8"))
    if receipt_data.get("output_layout") == "omega.woland.critique-loop-layout.v2":
        uts_file = run_folder / "uts.jsonl"
        if not uts_file.is_file() or sha256_ref(uts_file.read_bytes()) != receipt_data.get("uts_sha256"):
            return Err(Refusal(code="UTS_DIGEST_MISMATCH", message="Retained trace bytes changed", locus=_LOCUS))
    dda_steps: list[dict[str, Any]] = []
    if dda_file.is_file():
        for line in dda_file.read_text(encoding="utf-8").splitlines():
            if line.strip():
                dda_steps.append(json.loads(line))

    expected_receipt_id = content_addressed_receipt_id(novella_text, dda_steps, summary_data, native_support=DefaultNativeOperationPort())
    actual_receipt_id = receipt_data.get("receipt_id")
    if actual_receipt_id != expected_receipt_id:
        return Err(Refusal(code="RECEIPT_ID_MISMATCH", message=f"Content-addressed receipt mismatch: {actual_receipt_id} != {expected_receipt_id}", locus=_LOCUS))
    verified_steps.append(f"Woland content-addressed receipt verified: {actual_receipt_id}")

    return Ok(
        ReplayVerificationReportV1(
            run_key=run_key,
            run_dir=str(run_folder),
            rounds_verified=len(rounds),
            all_digests_matched=True,
            all_oracles_reproduced=True,
            cemetery_verified=True,
            receipt_id_verified=True,
            verified_steps=tuple(verified_steps),
            authority_effect="None",
        )
    )


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python -m omega_engine_woland.replay <path_to_run_folder_or_manifest>")
        sys.exit(1)
    target = Path(sys.argv[1])
    res = verify_bout_replay(target)
    if res.is_err:
        err = res.unwrap_err()
        print(f"[-] REPLAY VERIFICATION FAILED: {err.code}: {err.message}", file=sys.stderr)
        sys.exit(1)
    report = res.unwrap()
    print("================================================================================")
    print("  OEWOLAND CRITIQUE BOUT: DETERMINISTIC OFFLINE REPLAY VERIFICATION PASSED      ")
    print("================================================================================")
    print(f"Run Key:             {report.run_key}")
    print(f"Run Directory:       {report.run_dir}")
    print(f"Rounds Verified:     {report.rounds_verified}")
    print(f"Digests Matched:     {report.all_digests_matched}")
    print(f"Oracle Reproduced:   {report.all_oracles_reproduced}")
    print(f"Cemetery Verified:   {report.cemetery_verified}")
    print(f"Receipt ID Verified: {report.receipt_id_verified}")
    print("--------------------------------------------------------------------------------")
    for step in report.verified_steps:
        print(f"  [PASS] {step}")
    print("================================================================================")
    sys.exit(0)
