"""Terminal and Markdown Report Presenter.

AuthorityEffect: None.

Formats verification gates, swarm deliberation turns, claim audits,
and Stage Ω republication referee gate receipts.
"""

from __future__ import annotations

from typing import Any, List

from ..domain.models.lake_totality import LakeTotalityReceipt
from ..domain.models.republication_checklist import RepublicationGateReceipt
from ..domain.swarms.deliberation import DeliberationBout
from ..use_cases.atlas_reconciliation import AtlasAssetReport, AtlasStatusReport
from ..use_cases.claim_hygiene_auditor import ClaimHygieneReport
from ..use_cases.verification_52_gate import Gate52Report


class ReportPresenter:
    """Renders structured reports to formatted terminal output or Markdown."""

    @staticmethod
    def render_republication_receipt(receipt: RepublicationGateReceipt) -> str:
        lines: List[str] = [
            "=" * 72,
            f"  STAGE Ω CANONICAL SEVERE ZENODO REPUBLICATION GATE: [{receipt.status}]",
            "=" * 72,
            f"  Catalog Version: {receipt.catalog_version}",
            f"  Verdict:         {receipt.verdict}",
            f"  Paper Path:      {receipt.paper_path}",
            f"  Monograph:       {receipt.monograph_path}",
            f"  Snapshot SHA256: {receipt.snapshot_sha256[:16]}...",
            f"  Payload Files:   {len(receipt.files)}",
            f"  Checks Count:    {receipt.counts}",
            f"  AuthorityEffect: {receipt.authority_effect}",
            "-" * 72,
        ]

        # Group by channel
        channels: dict[str, list] = {}
        for check in receipt.checks:
            channels.setdefault(check.channel, []).append(check)

        for ch in sorted(channels.keys()):
            items = channels[ch]
            pass_count = sum(1 for it in items if it.status == "PASS")
            lines.append(f"  --- Channel {ch} ({pass_count}/{len(items)} passed) ---")
            for it in items:
                mark = f"[{it.status}]"
                lines.append(f"    {mark:<15} {it.id} ({it.method}): {it.requirement}")
                if it.status not in ("PASS", "NOT_APPLICABLE"):
                    lines.append(f"      Detail: {it.detail}")

        if receipt.errors:
            lines.append("-" * 72)
            lines.append(f"  BLOCKING ERRORS & UNVERIFIED OBLIGATIONS ({len(receipt.errors)}):")
            for err in receipt.errors[:10]:
                lines.append(f"    ! {err}")
            if len(receipt.errors) > 10:
                lines.append(f"    ... and {len(receipt.errors) - 10} more unverified obligations.")

        lines.append("=" * 72)
        return "\n".join(lines)

    @staticmethod
    def render_gate52(report: Gate52Report) -> str:
        status_str = "PASS" if report.passed else "FAIL"
        lines: List[str] = [
            "=" * 65,
            f"  52-POINT REPUBLICATION GATE EVALUATION: [{status_str}]",
            "=" * 65,
            f"  Static Predicates:  {report.static_passed_count}/27",
            f"  Dynamic Obligations:{report.dynamic_passed_count}/25",
            f"  Total Score:        {report.total_passed_count}/52",
            f"  AuthorityEffect:    {report.authority_effect}",
            "-" * 65,
        ]

        for item in report.items:
            marker = "[PASS]" if item.passed else "[FAIL]"
            lines.append(f"  {marker} #{item.item_id:02d} ({item.category}) {item.name}: {item.details}")

        lines.append("=" * 65)
        return "\n".join(lines)

    @staticmethod
    def render_claim_hygiene(report: ClaimHygieneReport) -> str:
        status_str = "PASS" if report.passed else "VIOLATIONS DETECTED"
        lines: List[str] = [
            "=" * 65,
            f"  CLAIM HYGIENE & BS FIREWALL AUDIT: [{status_str}]",
            "=" * 65,
            f"  Total Violations: {report.total_violations}",
            f"  AuthorityEffect:  {report.authority_effect}",
            "-" * 65,
        ]

        for v in report.violations:
            lines.append(f"  Line {v.line_number:03d}: '{v.matched_word}'")
            lines.append(f"    Suggested Replacement: {v.suggested_replacement}")
            lines.append(f"    Context: {v.context_snippet}")
            lines.append("")

        lines.append("=" * 65)
        return "\n".join(lines)

    @staticmethod
    def render_deliberation(bout: DeliberationBout) -> str:
        lines: List[str] = [
            "=" * 65,
            f"  SWARM DELIBERATION BOUT: {bout.bout_id}",
            "=" * 65,
            f"  Consensus Status: {bout.status.value}",
            f"  Turns Executed:   {len(bout.turns)}",
            "-" * 65,
        ]

        for t in bout.turns:
            mark = "[AGREE]" if t.passed_checks else "[OBJECTION]"
            lines.append(f"  {mark} Turn {t.turn_index} by {t.persona_id} ({t.input_colour.value} -> {t.output_colour.value})")
            for f in t.findings:
                lines.append(f"    - {f}")

        if bout.witness_records:
            lines.append("-" * 65)
            lines.append(f"  Certified Peer-Review Witness Records ({len(bout.witness_records)}):")
            for w in bout.witness_records:
                mark = "[PASS]" if w.status == "PASS" else "[FAIL]"
                lines.append(f"  {mark} {w.check_id} ({w.source_colour} -> {w.target_colour}): {w.obligation}")
                lines.append(f"       Auditor: {w.auditor_persona} ({w.governing_skill})")
                for f in w.findings:
                    lines.append(f"       - {f}")

        if bout.unresolved_objections:
            lines.append("-" * 65)
            lines.append("  Unresolved Objections:")
            for obj in bout.unresolved_objections:
                lines.append(f"    ! {obj}")

        lines.append("=" * 65)
        return "\n".join(lines)

    @staticmethod
    def render_atlas_status(status: AtlasStatusReport) -> str:
        lines: List[str] = [
            "=" * 70,
            "  CODA RESEARCH ATLAS RECONCILIATION: [STATUS REPORT]",
            "=" * 70,
            f"  Catalog Path:           {status.catalog_path}",
            f"  Total Floors:           {status.total_floors}",
            f"  Total Shelves:          {status.total_shelves}",
            f"  Total Books:            {status.total_books}",
            f"  Chapters On Disk:       {status.chapters_on_disk}",
            f"  Monographs On Disk:     {status.monographs_on_disk}",
            f"  6-Section Compliant:    {status.structure_compliant_count}",
            f"  Total Findings:         {status.total_findings} (Blockers: {status.blocker_findings}, Warnings: {status.warning_findings}, Advisories: {status.advisory_findings})",
            f"  AuthorityEffect:        {status.authority_effect}",
        ]
        if status.lake_audited_count > 0:
            lines.append(
                f"  Lean 4 Lake Totality:   {status.lake_audited_count} audited "
                f"({status.lake_passed_count} PASS, {status.lake_defect_count} DEFECTS)"
            )
        lines.extend([
            "-" * 70,
            "  Lifecycle Distribution:",
        ])
        for state, count in sorted(status.lifecycle_counts.items()):
            lines.append(f"    - {state:<16}: {count}")
        lines.append("=" * 70)
        return "\n".join(lines)

    @staticmethod
    def render_atlas_asset(diag: AtlasAssetReport) -> str:
        status_str = "PASS" if diag.passed else "OBSTRUCTIONS DETECTED"
        lines: List[str] = [
            "=" * 70,
            f"  ATLAS ASSET RECONCILIATION: [{status_str}]",
            "=" * 70,
            f"  EADC Address:      {diag.eadc}",
            f"  Book ID:           {diag.book_id}",
            f"  Title:             {diag.title}",
            f"  Lifecycle State:   {diag.lifecycle_state}",
            f"  Chapter Dir:       {diag.chapter_path or '<NOT FOUND>'}",
            f"  Monograph:         {diag.monograph_path or '<NOT FOUND>'}",
            f"  Sections Found:    {list(diag.sections_found)} / 6",
            f"  Missing Sections:  {list(diag.missing_sections)}",
            f"  Claim Ledger:      {'YES' if diag.has_claim_ledger else 'NO'}",
            f"  Lean 4 Proofs:     {'YES' if diag.has_lean4 else 'NO'}",
            f"  Notebooks Valid:   {'YES' if diag.has_companion_notebooks else 'NONE'}",
            f"  AuthorityEffect:   {diag.authority_effect}",
            "-" * 70,
        ]
        if diag.lake_totality:
            lake_pass = diag.lake_totality.get("passed", False)
            lines.append(f"  Lake Totality:     {'[PASS]' if lake_pass else '[DEFECT]'}")
            four_list = diag.lake_totality.get("four_list", {})
            if four_list:
                lines.append(f"    - Four-List Bijective: {four_list.get('is_bijective')}")
                lines.append(f"    - FS Modules:          {len(four_list.get('filesystem_files', []))}")
                lines.append(f"    - Manifest Targets:    {len(four_list.get('manifest_targets', []))}")
            ax_audit = diag.lake_totality.get("axiom_audit", {})
            if ax_audit:
                lines.append(f"    - Kernel Axiom Purity: {'PASS' if ax_audit.get('passed') else 'FAIL'}")
                if ax_audit.get("synthetic_axioms"):
                    lines.append(f"    - Synthetic Axioms:    {ax_audit.get('synthetic_axioms')}")
                if ax_audit.get("sorry_occurrences"):
                    lines.append(f"    - Sorry Count:         {len(ax_audit.get('sorry_occurrences', []))}")

        if diag.findings:
            lines.append(f"  Primitive Differences & Obstructions ({len(diag.findings)}):")
            for f in diag.findings:
                lines.append(f"    [{f.severity:<7}] {f.code}: {f.message} (Target: {f.target})")
        else:
            lines.append("  [PASS] Zero primitive differences or structural defects detected.")
        lines.append("=" * 70)
        return "\n".join(lines)

    @staticmethod
    def render_lake_totality(receipt: LakeTotalityReceipt) -> str:
        status_str = "PASS" if receipt.passed else "OBSTRUCTIONS DETECTED"
        lines: List[str] = [
            "=" * 70,
            f"  LEAN 4 LAKE TOTALITY SYNC GUARD: [{status_str}]",
            "=" * 70,
            f"  EADC Address:        {receipt.eadc}",
            f"  Book ID:             {receipt.book_id}",
            f"  Lean Root:           {receipt.lean_root or '<NONE>'}",
            f"  Lakefile Path:       {receipt.lakefile_path or '<NONE>'}",
            f"  Compilation Verdict: {receipt.compilation_verdict}",
            f"  AuthorityEffect:     {receipt.authority_effect}",
            "-" * 70,
            "  Four-List Totality Audit:",
            f"    - Bijective Parity:    {'YES' if receipt.four_list.is_bijective else 'NO'}",
            f"    - Filesystem Modules:  {len(receipt.four_list.filesystem_files)}",
            f"    - Manifest Targets:    {len(receipt.four_list.manifest_targets)}",
            f"    - Pinned Targets:      {len(receipt.four_list.pinned_list)}",
            f"    - Lakefile Roots:      {len(receipt.four_list.lakefile_roots)}",
        ]
        if receipt.four_list.discrepancies:
            lines.append("    - Discrepancies:")
            for k, v in receipt.four_list.discrepancies.items():
                lines.append(f"        * {k}: {v[:5]}")

        lines.extend([
            "-" * 70,
            "  Axiom Purity & Sorry Check:",
            f"    - Purity Status:       {'PASS' if receipt.axiom_audit.passed else 'DEFECT'}",
            f"    - Detected Axioms:     {list(receipt.axiom_audit.detected_axioms)}",
            f"    - Synthetic Axioms:    {list(receipt.axiom_audit.synthetic_axioms)}",
            f"    - Sorry Occurrences:   {len(receipt.axiom_audit.sorry_occurrences)}",
            "-" * 70,
        ])

        if receipt.findings:
            lines.append(f"  Findings ({len(receipt.findings)}):")
            for f in receipt.findings:
                sev = f.get("severity", "BLOCKER")
                lines.append(f"    [{sev:<7}] {f.get('code')}: {f.get('message')} (Target: {f.get('target')})")
        else:
            lines.append("  [PASS] Zero Lean 4 totality or axiom purity defects detected.")
        lines.append("=" * 70)
        return "\n".join(lines)

    @staticmethod
    def render_channel_e_receipts(
        e04: Any,
        e05: Any,
    ) -> str:
        lines: List[str] = [
            "=" * 72,
            f"  CHANNEL E RUNTIME VERIFICATION: [{e04.status} / {e05.status}]",
            "=" * 72,
            f"  Paper ID:        {e04.paper_id}",
            f"  Snapshot SHA256: {e04.snapshot_sha256[:16]}...",
            f"  Timestamp UTC:   {e04.timestamp_utc}",
            "  AuthorityEffect: None",
            "-" * 72,
            f"  [CHECK E04] Exact Arithmetic and Malformed Input Refusal: [{e04.status}]",
            f"    Test Suite:    {e04.test_suite_file} ({e04.passed_pytest_tests} pytest tests passed)",
            f"    Refusal Ratio: {e04.probes_refused}/{e04.probes_evaluated} adversarial probes refused fail-closed",
        ]
        for p in e04.probe_results:
            mark = "[REFUSED]" if p.refused else "[UNCAUGHT]"
            lines.append(f"      {mark} {p.probe_id:<22} ({p.attack_category}): {p.actual_exception}")

        lines.extend([
            "-" * 72,
            f"  [CHECK E05] Certificate and Verifier Tamper Rejection: [{e05.status}]",
            f"    Test Suite:    {e05.test_suite_file} ({e05.passed_pytest_tests} pytest tests passed)",
            f"    Mutants Kill:  {e05.mutants_killed}/{e05.mutants_evaluated} injected attack mutants killed",
        ])
        for k in e05.kill_results:
            mark = "[KILLED]" if k.killed else "[SURVIVED]"
            lines.append(f"      {mark} {k.mutant_id:<26}: {k.diagnostic_detail}")

        lines.append("=" * 72)
        return "\n".join(lines)

