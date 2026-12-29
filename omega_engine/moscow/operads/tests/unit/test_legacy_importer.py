"""Unit tests for LegacyStackImporter (Features 21 & 23).

AuthorityEffect: None
"""

from __future__ import annotations

from omega_engine_epistemic_immune_system.domain.thymus import ThymusGate
from omega_engine.moscow.operads.application.legacy_importer import LegacyStackImporter
from omega_engine.moscow.operads.domain.skill_garden.skill_definition import SkillDefinition
from omega_engine_operations.domain.rop.result import Err, Ok


def test_parse_valid_skill_markdown():
    importer = LegacyStackImporter()
    md = """---
name: proof_verifier
description: Formally verify Lean 4 proofs
in_colour: Proof
out_colour: Receipt
idempotent: true
deny:
  - '\\bsorry\\b'
---
## Verification Engine
This engine certifies Lean 4 proofs.
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Ok)
    skill: SkillDefinition = res.value
    assert skill.name == "proof_verifier"
    assert skill.description == "Formally verify Lean 4 proofs"
    assert skill.in_colour == "Proof"
    assert skill.out_colour == "Receipt"
    assert skill.is_idempotent is True
    assert "\\bsorry\\b" in skill.deny_patterns
    assert skill.token_cost > 0
    assert skill.prompt_digest != ""


def test_empty_skill_markdown_returns_refusal():
    importer = LegacyStackImporter()
    res = importer.parse_skill_markdown("")
    assert isinstance(res, Err)
    assert res.error.code == "EMPTY_SKILL"

    res_spaces = importer.parse_skill_markdown("   \n\t  ")
    assert isinstance(res_spaces, Err)
    assert res_spaces.error.code == "EMPTY_SKILL"


def test_missing_frontmatter_returns_refusal():
    importer = LegacyStackImporter()
    res = importer.parse_skill_markdown("Just text without any frontmatter dashes")
    assert isinstance(res, Err)
    assert res.error.code == "MISSING_FRONTMATTER"

    res_unclosed = importer.parse_skill_markdown("---\nname: unclosed\nbody without end")
    assert isinstance(res_unclosed, Err)
    assert res_unclosed.error.code == "MISSING_FRONTMATTER"


def test_malformed_yaml_frontmatter_returns_refusal():
    importer = LegacyStackImporter()
    md = "---\n[invalid: yaml: syntax:\n---\nbody"
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "MALFORMED_FRONTMATTER"


def test_unsafe_pattern_rejected():
    importer = LegacyStackImporter()
    md = """---
name: redos_skill
deny:
  - '(a+)+$'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "UNSAFE_PATTERN" in res.error.message


def test_thymus_autoimmune_apoptosis_rejected():
    gate = ThymusGate(self_panel=["def clean_routine(): pass"])
    importer = LegacyStackImporter(thymus_gate=gate)
    md = """---
name: autoimmune_skill
deny:
  - 'clean_routine'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "AUTOIMMUNE_APOPTOSIS" in res.error.message


def test_duplicate_skill_admission_refused():
    importer = LegacyStackImporter()
    md = "---\nname: singleton_skill\n---\nbody"
    res1 = importer.parse_skill_markdown(md)
    assert isinstance(res1, Ok)

    res2 = importer.parse_skill_markdown(md)
    assert isinstance(res2, Err)
    assert res2.error.code == "DUPLICATE_SKILL_REFUSED"


def test_import_from_text_parses_rules_and_bullets():
    importer = LegacyStackImporter()
    rules = """# Constitutional Rules
- Never fabricate certificates
* Enforce deny: `\\bproves\\b` in public prose
- Preserve exact rational representations
"""
    skills = [
        ("clean_code", "Clean code formatter", "body of clean code"),
        ("audit_proof", "Audit formal proof", "body of audit proof"),
    ]
    res = importer.import_from_text(rules, skills)
    assert isinstance(res, Ok)
    stack = res.value
    assert len(stack.prose_rules) == 3
    assert len(stack.skills) == 2
    assert len(stack.candidate_ops) == 2
    assert stack.total_token_cost > 0


def test_quoted_false_idempotent_is_false_and_bad_values_refuse_and_metadata_kept() -> None:
    from omega_engine.moscow.operads.application.legacy_importer import LegacyStackImporter
    from omega_engine_operations.domain.rop.result import Err, Ok

    def parse(front: str):
        return LegacyStackImporter().parse_skill_markdown(f"---\nname: s\n{front}\n---\nbody\n")

    quoted_false = parse('idempotent: "false"')
    assert isinstance(quoted_false, Ok) and quoted_false.value.is_idempotent is False
    assert parse("idempotent: true").value.is_idempotent is True
    assert isinstance(parse("idempotent: maybe"), Err)
    assert isinstance(parse("idempotent: 1"), Err)
    assert isinstance(parse("deny: 5"), Err)
    kept = parse('owner: alice\ntags: [a, b]')
    assert isinstance(kept, Ok)
    assert dict(kept.value.metadata) == {"owner": '"alice"', "tags": '["a", "b"]'}
