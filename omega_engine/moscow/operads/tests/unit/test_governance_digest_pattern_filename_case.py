from omega_engine.moscow.operads.infrastructure.fs.fs_governance_corpus_adapter import (
    FsGovernanceCorpusAdapter,
)


def test_pattern_discovery_accepts_lowercase_prefixes(tmp_path):
    patterns = tmp_path / ".agents" / "patterns"
    patterns.mkdir(parents=True)
    for name in ("AP_upper.md", "ap_lower.md", "hp_lower.md", "notes.md"):
        (patterns / name).write_text("---\nname: example\n---\n", encoding="utf-8")

    records = FsGovernanceCorpusAdapter(tmp_path).load().patterns

    assert {record.relative_path for record in records} == {
        ".agents/patterns/AP_upper.md",
        ".agents/patterns/ap_lower.md",
        ".agents/patterns/hp_lower.md",
    }
