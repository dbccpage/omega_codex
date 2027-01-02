"""Non-authoritative Markdown view of an LLM turn run root.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_pfp.domain.validation import (
    _fail,
)

from .llm_turn_aggregate import (
    REFUSAL_MARKDOWN_CLAIM_INJECTION,
    REFUSAL_REFUSAL_ERASURE,
    LlmTurnRunRootV1,
)


def render_llm_turn_run_root_markdown(root: LlmTurnRunRootV1) -> str:
    """Render a non-authoritative Markdown view of a verified run root."""
    if not isinstance(root, LlmTurnRunRootV1):
        raise TypeError("root must be a LlmTurnRunRootV1")
    lines = [
        "# LLM Turn Run Root",
        "",
        f"- run_root_id: `{root.run_root_id}`",
        f"- task_packet_id: `{root.task_packet_id}`",
        f"- task_packet_sha256: `{root.task_packet_sha256}`",
        f"- turn_kind: `{root.turn_kind}`",
        f"- terminal_status: `{root.terminal_status}`",
        f"- authority_effect: `{root.authority_effect}`",
        "",
        "## Candidates",
    ]
    if root.candidate_ids:
        for candidate_id in root.candidate_ids:
            lines.append(f"- `{candidate_id}`")
    else:
        lines.append("- (none)")
    lines.extend(["", "## Content"])
    if root.content_ids:
        for content_id in root.content_ids:
            lines.append(f"- `{content_id}`")
    else:
        lines.append("- (none)")
    lines.extend(["", "## Attempts"])
    if root.attempts:
        for attempt in root.attempts:
            lines.append(
                f"- attempt[{attempt.attempt_index}] disposition=`{attempt.disposition}` "
                f"candidate=`{attempt.candidate_id}` content=`{attempt.content_id}`"
            )
            if attempt.refusal_codes:
                lines.append(
                    "  refusals: "
                    + ", ".join(f"`{code}`" for code in attempt.refusal_codes)
                )
    else:
        lines.append("- (none)")
    lines.extend(["", "## Refusals"])
    if root.refusals:
        for code in root.refusals:
            lines.append(f"- `{code}`")
    else:
        lines.append("- (none)")
    lines.extend(["", "## Open obstructions"])
    if root.open_obstruction_ids:
        for code in root.open_obstruction_ids:
            lines.append(f"- `{code}`")
    else:
        lines.append("- (none)")
    lines.append("")
    lines.append(
        "_This Markdown is a non-authoritative rendering. "
        "Machine state lives in the run root._"
    )
    lines.append("")
    return "\n".join(lines)


def verify_markdown_does_not_mutate_claims(
    root: LlmTurnRunRootV1, markdown: str
) -> None:
    """Fail closed if rendered Markdown erases a refusal or invents a claim."""
    if type(markdown) is not str:
        raise TypeError("markdown must be a string")
    for code in root.refusals:
        if f"`{code}`" not in markdown:
            _fail(REFUSAL_REFUSAL_ERASURE)
    forbidden_phrases = (
        "promotion_eligible",
        "promotion eligible",
        "trusted proposal",
        "verified safe to merge",
        "authority_effect: `Promote`",
        "authority_effect: Promote",
    )
    lowered = markdown.casefold()
    for phrase in forbidden_phrases:
        if phrase.casefold() in lowered:
            _fail(REFUSAL_MARKDOWN_CLAIM_INJECTION)
    if f"`{root.terminal_status}`" not in markdown:
        _fail(REFUSAL_MARKDOWN_CLAIM_INJECTION)
    if "`None`" not in markdown and "authority_effect: `None`" not in markdown:
        _fail(REFUSAL_MARKDOWN_CLAIM_INJECTION)
