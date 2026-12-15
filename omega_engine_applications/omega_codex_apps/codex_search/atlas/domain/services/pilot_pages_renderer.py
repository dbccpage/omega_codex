"""Pure domain renderer for the strictly three-page Algebrica-style Omega pilot (DER-52, DER-49, OWE-3665)
and T7-COR controlled staleness auditing.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Mapping, Sequence

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result
from .dag_v2_reader import (
    PILOT_CLAIM_IDS,
    PilotStalenessReport,
    evaluate_pilot_staleness,
    validate_pilot_source_manifest,
)


def _esc(text: str) -> str:
    return (
        str(text)
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
        .replace("'", "&#x27;")
    )


def _extract_canonical_prose_blocks(
    *,
    prose_texts: Sequence[str],
    exp: Mapping[str, Any],
) -> tuple[str, str, str]:
    """Bind example_paragraph and figure_and_caption dynamically to canonical prose sources."""
    raw_combined = "\n\n".join(t.strip() for t in prose_texts if t and t.strip()).strip()
    if not raw_combined:
        return "", str(exp["lead"]), str(exp["figure_caption"])

    paras: list[str] = []
    for block in re.split(r"\r?\n\s*\r?\n", raw_combined):
        cleaned = re.sub(r"\s+", " ", re.sub(r"(?m)^#+\s*", "", block)).strip()
        if cleaned:
            paras.append(cleaned)
    substantive = [p for p in paras if not p.startswith("<!--")]
    chosen_paras = substantive or paras
    if not chosen_paras:
        excerpt = raw_combined[:500]
        return excerpt, str(exp["lead"]), f"{exp['figure_caption']} [Canonical source: {excerpt}]"

    first_para = chosen_paras[0]
    if len(chosen_paras) > 1 and chosen_paras[-1] != first_para:
        example_body = f"{first_para[:420]} — {chosen_paras[-1][:360]}"
        tail_excerpt = chosen_paras[-1][:360]
    else:
        example_body = first_para[:760]
        tail_excerpt = first_para[:360]

    fig_para = next(
        (
            p
            for p in chosen_paras
            if any(k in p.lower() for k in ("figure", "parity", "frustrat", "shift", "matrix", "obstruction", "trace"))
        ),
        chosen_paras[1] if len(chosen_paras) > 1 else chosen_paras[0],
    )
    if tail_excerpt and tail_excerpt not in fig_para:
        fig_excerpt = f"{fig_para[:320]} | {tail_excerpt[:240]}"
    else:
        fig_excerpt = fig_para[:520]

    canonical_snippet = raw_combined[:500]
    figure_body = f"{exp['figure_caption']} [Canonical source: {fig_excerpt}]"
    return canonical_snippet, example_body, figure_body


@dataclass(frozen=True)
class RenderedPilotPage:
    """One rendered pilot page plus its structured outputs and exports."""

    claim_id: str
    title: str
    page_mode: str
    edition_revision: str
    page_status: str
    positive_label_allowed: bool
    requires_proof_replay: bool
    output_statuses: dict[str, str]
    html: str
    markdown_export: str
    json_export: dict[str, Any]
    bibtex_export: str


@dataclass(frozen=True)
class PilotBundleRenderResult:
    """Strictly three-page rendered pilot bundle bound to one edition and staleness report."""

    edition_revision: str
    pages: dict[str, RenderedPilotPage]
    staleness_report: PilotStalenessReport
    attribution: dict[str, Any]
    t7_cmp_status: str = "NOT_RUN"


_PAGE_EXPOSITION: dict[str, dict[str, Any]] = {
    "DER-52": {
        "lead": (
            "Three local parity windows on binary variables (x0 = x1, x1 = x2, x2 != x0) "
            "each admit valid assignments and every pair is jointly satisfiable, yet no single "
            "global assignment satisfies all three simultaneously."
        ),
        "figure_caption": (
            "Figure 1 (DER-52): Three-window parity frustration triangle. Lean checks individual "
            "window satisfiability and the three-window obstruction (three_window_frustrated_parity_obstruction); "
            "Rust checks pairwise joint satisfiability (three_window_frustration fixture). Does not establish a general gluing theorem."
        ),
        "medium_matrix": (
            ("Lean 4", "Individual window satisfiability, necessary overlap agreement of a global section, and three-window parity obstruction."),
            ("Rust check", "Pairwise joint satisfiability across all pairs of windows in the three_window_frustration fixture."),
            ("Excluded scope", "General gluing theorem or all-length cycle / noncontextual-fraction claims (L035-B11)."),
        ),
        "local_credit": "Omega Codex WDP reconstruction authors (original exposition inspired by Algebrica editorial clarity; zero copied Algebrica content).",
    },
    "DER-49": {
        "lead": (
            "Discrepancy and audit view: the manuscript and DAG statement assert general 3x3 integer/ring "
            "matrix word cyclic and reversal laws, whereas the registered Lean file checks recorded fractions, "
            "dimensions, and multiplicities in three supplied cases (m1, m2, m3), and Rust executes finite checks."
        ),
        "figure_caption": (
            "Figure 2 (DER-49 Audit Table): Claim-to-evidence scope comparison. Valid file paths and matching "
            "SHA-256 digests do not establish claim-to-proof correspondence; correspondence remains UNRESOLVED."
        ),
        "medium_matrix": (
            ("Manuscript / DAG", "Broad 3x3 integer/ring matrix word cyclic and reversal spectral statement."),
            ("Lean 4", "Narrower arithmetic, dimension, and multiplicity checks on three recorded cases (m1, m2, m3)."),
            ("Rust check", "Finite rational trace and transpose checks."),
            ("Correspondence", "UNRESOLVED — positive verification badge blocked pending full proof or narrowed claim."),
        ),
        "local_credit": "Omega Codex audit team (original discrepancy audit; inspired by Algebrica layout only).",
    },
    "OWE-3665": {
        "lead": (
            "Adding +100 maps scores (0, 1) to (100, 101): strict order is preserved while the model "
            "threshold outcome flips under bound 2. This counterexample refutes shift-invariant coincidence "
            "with the threshold criterion while leaving the positive report-grounded dominance bridge owed."
        ),
        "figure_caption": (
            "Figure 3 (OWE-3665): Order-preserving shift (0, 1) -> (100, 101) under +100. Refutes the tested "
            "shift-invariant equivalence; does NOT supply a positive report-grounded dominance bridge."
        ),
        "medium_matrix": (
            ("Refutation witness", "Scores (0, 1) vs shifted (100, 101) under bound 2 preserve order but change threshold result."),
            ("Obstructed inference", "Equivalence between RelationallyAligned and threshold RelationalAlignment fails on this family."),
            ("Residual obligation", "Positive report-grounded dominance bridge remains OPEN with explicit remaining terms."),
        ),
        "local_credit": "Omega Codex integration audit (original counterexample exposition; inspired by Algebrica layout only).",
    },
}


def render_three_page_pilot_bundle(
    *,
    manifest: Mapping[str, Any],
    current_digests: Mapping[str, str],
    nodes_by_id: Mapping[str, Mapping[str, Any]],
    prose_excerpts_by_path: Mapping[str, str],
    edition_label: str | None = None,
) -> Result[PilotBundleRenderResult, Refusal]:
    """Render strictly the three pilot pages (DER-52, DER-49, OWE-3665) and their exports."""
    val_res = validate_pilot_source_manifest(manifest)
    if val_res.is_err:
        return Err(val_res.unwrap_err())

    stale_res = evaluate_pilot_staleness(manifest, current_digests)
    if stale_res.is_err:
        return Err(stale_res.unwrap_err())
    staleness = stale_res.unwrap()

    edition_rev = edition_label or str(manifest.get("edition_revision", ""))
    attribution = dict(manifest.get("attribution") or {})
    rendered_pages: dict[str, RenderedPilotPage] = {}

    for page_spec in manifest["pages"]:
        cid = str(page_spec["claim_id"])
        if cid not in PILOT_CLAIM_IDS:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Unexpected non-pilot claim_id: {cid!r}."))

        page_status = staleness.page_statuses[cid]
        positive_blocked_by_staleness = cid in staleness.positive_label_blocked_pages
        correspondence_status = str(page_spec.get("correspondence_status", "UNRESOLVED"))
        page_mode = str(page_spec.get("page_mode", ""))
        # DER-49 discrepancy audit and OWE-3665 open remainder NEVER carry an unqualified positive proof badge
        positive_label_allowed = (
            page_status == "VALID"
            and not positive_blocked_by_staleness
            and correspondence_status != "UNRESOLVED"
            and page_mode not in ("discrepancy_audit", "negative_result_and_remainder")
        )
        requires_replay = cid in staleness.requires_proof_replay_pages

        node = nodes_by_id.get(cid, {})
        holds_on = [str(t) for t in (node.get("holds_on") or [])]
        statement = str(node.get("statement") or _PAGE_EXPOSITION[cid]["lead"])
        exp = _PAGE_EXPOSITION[cid]

        page_output_statuses = {
            str(out["output_id"]): staleness.output_statuses[str(out["output_id"])]
            for out in page_spec["outputs"]
        }

        prose_paths = [str(s["path"]) for s in page_spec["sources"] if s.get("kind") == "canonical_prose"]
        bound_prose_texts = [prose_excerpts_by_path[p] for p in prose_paths if p in prose_excerpts_by_path]
        canonical_prose_snippet, bound_example_body, bound_figure_body = _extract_canonical_prose_blocks(
            prose_texts=bound_prose_texts,
            exp=exp,
        )

        if page_status != "VALID":
            badge_text = "STALE_NEEDS_RE_REVIEW (positive verification label blocked)"
        elif page_mode == "negative_result_and_remainder":
            badge_text = "REFUTATION & OPEN REMAINDER (positive bridge label blocked)"
        elif not positive_label_allowed:
            badge_text = "UNRESOLVED CORRESPONDENCE (audit view — positive label blocked)"
        else:
            badge_text = f"SCOPED VIEW ({correspondence_status})"

        # Build output sections with explicit per-output data-output-id and data-status attributes
        output_blocks_html: list[str] = []
        output_records_json: list[dict[str, Any]] = []
        md_lines: list[str] = [
            f"# {cid}: {page_spec['title']}",
            "",
            f"- Edition: `{edition_rev}`",
            f"- Page Status: `{page_status}`",
            f"- Verification Badge: `{badge_text}`",
            f"- Positive Label Allowed: `{positive_label_allowed}`",
            f"- Correspondence Status: `{correspondence_status}`",
            f"- Terms (`holds_on`): {', '.join(f'`{t}`' for t in holds_on) if holds_on else '`none`'}",
            f"- Design Inspiration: {attribution.get('design_inspiration', 'Algebrica (inspiration only)')}",
            f"- Copied Algebrica Content: `{attribution.get('copied_algebrica_content', False)}`",
            "",
        ]

        for out in page_spec["outputs"]:
            oid = str(out["output_id"])
            okind = str(out["kind"])
            ostatus = page_output_statuses[oid]
            stale_banner = (
                " [STALE_NEEDS_RE_REVIEW: upstream bound source changed; positive label blocked]"
                if ostatus != "VALID"
                else ""
            )
            if okind == "example_paragraph":
                body = f"{bound_example_body}{stale_banner}"
            elif okind == "figure_and_caption":
                body = f"{bound_figure_body}{stale_banner}"
            elif okind == "status_panel":
                body = (
                    f"Status={ostatus}; Correspondence={correspondence_status}; "
                    f"PositiveLabelAllowed={positive_label_allowed}; "
                    f"RequiresProofReplay={requires_replay}.{stale_banner}"
                )
            else:
                body = (
                    f"Export bundle for {cid} at edition {edition_rev} (status={ostatus}, "
                    f"positive_label_allowed={positive_label_allowed}).{stale_banner}"
                )
            output_blocks_html.append(
                f'<section class="pilot-output" data-output-id="{_esc(oid)}" '
                f'data-output-kind="{_esc(okind)}" data-status="{_esc(ostatus)}">'
                f"<h3>{_esc(oid)} ({_esc(okind)}) — {_esc(ostatus)}</h3>"
                f"<p>{_esc(body)}</p>"
                f"</section>"
            )
            output_records_json.append(
                {
                    "output_id": oid,
                    "kind": okind,
                    "status": ostatus,
                    "depends_on_sources": list(out["depends_on_sources"]),
                    "positive_label_allowed": positive_label_allowed and ostatus == "VALID",
                    "body": body,
                }
            )
            md_lines.append(f"## {oid} ({okind}) [{ostatus}]")
            md_lines.append("")
            md_lines.append(body)
            md_lines.append("")

        distinctions_html = "".join(
            f"<li>{_esc(d)}</li>" for d in (page_spec.get("required_scope_distinctions") or [])
        )
        matrix_rows_html = "".join(
            f"<tr><th>{_esc(k)}</th><td>{_esc(v)}</td></tr>" for k, v in exp["medium_matrix"]
        )
        sources_html = "".join(
            f"<li><code>{_esc(s['source_id'])}</code> ({_esc(s['kind'])}): "
            f"<code>{_esc(s['path'])}</code> [pinned={_esc(s['sha256'][:12])}]</li>"
            for s in page_spec["sources"]
        )

        html_doc = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<title>{_esc(cid)} — {_esc(page_spec['title'])} ({_esc(edition_rev)})</title>
<style>
*{{box-sizing:border-box}}
body{{margin:0;background:#f7f8f1;color:#182c2d;font:16px/1.6 Georgia,serif;overflow-wrap:anywhere}}
main{{max-width:860px;margin:auto;padding:28px 20px}}
code{{overflow-wrap:anywhere;word-break:break-word}}
.badge{{display:inline-block;max-width:100%;padding:4px 10px;border-radius:4px;font:13px/1.3 Consolas,monospace;background:#e7eee6;border:1px solid #cbd6cd}}
.badge[data-stale="true"]{{background:#f8dfd9;border-color:#b34738;color:#7a1f14}}
.pilot-output{{background:#fffef9;border:1px solid #cbd6cd;border-radius:6px;padding:14px;margin:14px 0}}
table{{border-collapse:collapse;width:100%;table-layout:fixed;margin:12px 0}}th,td{{border:1px solid #cbd6cd;padding:8px;text-align:left;overflow-wrap:anywhere;word-break:break-word}}
footer{{margin-top:24px;border-top:1px solid #cbd6cd;padding-top:12px;font:13px/1.4 "Segoe UI",sans-serif;color:#506561}}
@media(max-width:720px){{main{{padding:18px 14px}}th,td{{padding:6px;font-size:14px}}}}
</style>
</head>
<body data-claim-id="{_esc(cid)}" data-edition="{_esc(edition_rev)}" data-page-status="{_esc(page_status)}" data-positive-label-allowed="{str(positive_label_allowed).lower()}">
<main>
<header>
  <div class="badge" data-stale="{str(page_status != 'VALID').lower()}">{_esc(badge_text)}</div>
  <h1>{_esc(cid)}: {_esc(page_spec['title'])}</h1>
  <nav aria-label="Exports for {_esc(cid)}"><a href="{_esc(cid.lower().replace('-', '_'))}.md">Markdown</a> <a href="{_esc(cid.lower().replace('-', '_'))}.export.json">JSON</a> <a href="{_esc(cid.lower().replace('-', '_'))}.bib">BibTeX</a></nav>
  <p><strong>Canonical statement:</strong> {_esc(statement)}</p>
  <p><strong>Terms (holds_on):</strong> {_esc(', '.join(holds_on) if holds_on else 'none')}</p>
</header>
<section aria-label="Scope distinctions">
  <h2>Scope &amp; Evidence Qualifications</h2>
  <ul>{distinctions_html}</ul>
  <table><tbody>{matrix_rows_html}</tbody></table>
</section>
<section aria-label="Canonical derivation excerpt">
  <h2>Canonical Source Binding</h2>
  <p>{_esc(canonical_prose_snippet or exp['lead'])}</p>
  <ul>{sources_html}</ul>
</section>
<section aria-label="Bound pilot outputs">
  <h2>Tracked Outputs</h2>
  {"".join(output_blocks_html)}
</section>
<footer>
  <p><strong>Attribution:</strong> {_esc(exp['local_credit'])}</p>
  <p><strong>Design inspiration:</strong> {_esc(attribution.get('design_inspiration', ''))} (copied_algebrica_content=false)</p>
  <p><strong>AuthorityEffect:</strong> None · <strong>Edition:</strong> {_esc(edition_rev)}</p>
</footer>
</main>
</body>
</html>
"""

        json_export: dict[str, Any] = {
            "schema_version": "omega_codex.pilot_page_export/1",
            "authority_effect": "None",
            "claim_id": cid,
            "title": str(page_spec["title"]),
            "page_mode": str(page_spec["page_mode"]),
            "edition_revision": edition_rev,
            "page_status": page_status,
            "correspondence_status": correspondence_status,
            "positive_label_allowed": positive_label_allowed,
            "requires_proof_replay": requires_replay,
            "holds_on": holds_on,
            "required_scope_distinctions": list(page_spec.get("required_scope_distinctions") or []),
            "outputs": output_records_json,
            "sources": [dict(s) for s in page_spec["sources"]],
            "attribution": {
                **attribution,
                "local_credit": exp["local_credit"],
            },
        }
        bibtex_export = (
            f"@misc{{omega_pilot_{cid.lower().replace('-', '_')},\n"
            f"  author = {{Omega Codex Contributors}},\n"
            f"  title = {{{cid}: {page_spec['title']}}},\n"
            f"  year = {{2026}},\n"
            f"  note = {{Edition: {edition_rev}; Status: {page_status}; "
            f"Design inspiration: Algebrica (zero copied content)}}\n"
            f"}}\n"
        )

        rendered_pages[cid] = RenderedPilotPage(
            claim_id=cid,
            title=str(page_spec["title"]),
            page_mode=str(page_spec["page_mode"]),
            edition_revision=edition_rev,
            page_status=page_status,
            positive_label_allowed=positive_label_allowed,
            requires_proof_replay=requires_replay,
            output_statuses=page_output_statuses,
            html=html_doc,
            markdown_export="\n".join(md_lines).rstrip() + "\n",
            json_export=json_export,
            bibtex_export=bibtex_export,
        )

    return Ok(
        PilotBundleRenderResult(
            edition_revision=edition_rev,
            pages=rendered_pages,
            staleness_report=staleness,
            attribution=attribution,
            t7_cmp_status="NOT_RUN",
        )
    )


def audit_t7_cor_invalidation(
    *,
    bundle: PilotBundleRenderResult,
    expected_stale_outputs: Sequence[str],
    expected_valid_pages: Sequence[str],
    expected_blocked_positive_pages: Sequence[str],
) -> Result[dict[str, Any], Refusal]:
    """Audit a rendered pilot bundle against an independently enumerated expected T7-COR impact set.

    Fails closed if ANY expected stale output (paragraph, figure/caption, status panel, or export)
    retained a VALID status or positive label in either HTML or JSON/Markdown exports.
    """
    all_output_statuses: dict[str, str] = {}
    all_output_positive: dict[str, bool] = {}
    all_html_by_output: dict[str, str] = {}
    all_md_by_output: dict[str, str] = {}
    all_kind_by_output: dict[str, str] = {}
    for cid, page in bundle.pages.items():
        for out_rec in page.json_export["outputs"]:
            oid = str(out_rec["output_id"])
            all_output_statuses[oid] = str(out_rec["status"])
            all_output_positive[oid] = bool(out_rec["positive_label_allowed"])
            all_html_by_output[oid] = page.html
            all_md_by_output[oid] = page.markdown_export
            all_kind_by_output[oid] = str(out_rec.get("kind", ""))

    missed_stale: list[str] = []
    leaked_positive: list[str] = []
    for expected_oid in expected_stale_outputs:
        if all_output_statuses.get(expected_oid) != "STALE_NEEDS_RE_REVIEW":
            missed_stale.append(expected_oid)
        if all_output_positive.get(expected_oid, True) is True:
            leaked_positive.append(expected_oid)

        # Verify the SPECIFIC <section data-output-id="..."> tag carries data-status="STALE_NEEDS_RE_REVIEW"
        html_src = all_html_by_output.get(expected_oid, "")
        marker = f'data-output-id="{_esc(expected_oid)}"'
        idx = html_src.find(marker)
        if idx == -1:
            if expected_oid not in missed_stale:
                missed_stale.append(expected_oid)
        else:
            tag_end = html_src.find(">", idx)
            section_open_tag = html_src[idx : tag_end + 1] if tag_end != -1 else ""
            if 'data-status="STALE_NEEDS_RE_REVIEW"' not in section_open_tag:
                if expected_oid not in missed_stale:
                    missed_stale.append(expected_oid)

        # Verify Markdown export heading for this exact output carries [STALE_NEEDS_RE_REVIEW]
        md_src = all_md_by_output.get(expected_oid, "")
        okind = all_kind_by_output.get(expected_oid, "")
        expected_md_heading = f"## {expected_oid} ({okind}) [STALE_NEEDS_RE_REVIEW]"
        if expected_md_heading not in md_src:
            if expected_oid not in missed_stale:
                missed_stale.append(expected_oid)

    bad_valid_pages = [
        cid for cid in expected_valid_pages if bundle.pages[cid].page_status != "VALID"
    ]
    bad_positive_pages = [
        cid for cid in expected_blocked_positive_pages if bundle.pages[cid].positive_label_allowed
    ]

    if missed_stale or leaked_positive or bad_valid_pages or bad_positive_pages:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"T7-COR audit failed: missed_stale={missed_stale}, leaked_positive={leaked_positive}, "
                f"bad_valid_pages={bad_valid_pages}, bad_positive_pages={bad_positive_pages}.",
            )
        )
    return Ok(
        {
            "edition_revision": bundle.edition_revision,
            "verified_stale_outputs": list(expected_stale_outputs),
            "verified_valid_pages": list(expected_valid_pages),
            "verified_blocked_positive_pages": list(expected_blocked_positive_pages),
        }
    )


__all__ = [
    "PilotBundleRenderResult",
    "RenderedPilotPage",
    "audit_t7_cor_invalidation",
    "render_three_page_pilot_bundle",
]
