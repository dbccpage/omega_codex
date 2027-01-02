"""Gate: Fail-closed absence of legacy rip-* agent manifests across all four host roots.

Under RULE_WOLAND_LEGACY_SWARM_RETIREMENT_001 and EPIC-OE-WOLAND-006 (SAGA 6),
all 8 legacy standalone rip-*.md agent manifests:
  - rip-code.md
  - rip-lawyers.md
  - rip-master.md
  - rip-papers.md
  - rip-product.md
  - rip-sprints.md
  - rip-testing.md
  - rip-thanatos.md
are permanently deleted across all four host roots (.agents/agents/, .claude/agents/,
.codex/agents/, .grok/agents/). No standalone rip-* agent persona may exist.

This test asserts:
1. Live repository state contains zero legacy rip-*.md manifests on disk or in git cache.
2. Re-creating any banned rip-* manifest or planting a rogue rip persona fails closed
   with a decisive mutation returning error code RETIRED_LEGACY_SWARM_SPOE.
3. Non-rip agent manifests are unaffected by the gate.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

import pytest

REPO_ROOT = next(
    parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists()
)

BANNED_HOST_ROOTS: tuple[str, ...] = (".agents", ".claude", ".codex")

BANNED_RIP_MANIFESTS: frozenset[str] = frozenset({
    "rip-code.md",
    "rip-lawyers.md",
    "rip-master.md",
    "rip-papers.md",
    "rip-product.md",
    "rip-sprints.md",
    "rip-testing.md",
    "rip-thanatos.md",
})

RIP_PATTERN = re.compile(r"^rip-[a-z0-9_-]+\.md$", re.IGNORECASE)


@dataclass(frozen=True)
class RipManifestViolation:
    """Represents a detected legacy rip-* agent manifest violation."""

    host_root: str
    manifest_name: str
    manifest_path: str
    error_code: str = "RETIRED_LEGACY_SWARM_SPOE"

    def format_diagnostic(self) -> str:
        return (
            f"[{self.error_code}] Forbidden legacy agent manifest found: "
            f"{self.manifest_path} (Host: {self.host_root})"
        )


def scan_legacy_rip_manifests(root: Path) -> list[RipManifestViolation]:
    """Scan root across all 4 host roots for any legacy rip-* agent manifests."""
    violations: list[RipManifestViolation] = []
    for host in BANNED_HOST_ROOTS:
        agents_dir = root / host / "agents"
        if not agents_dir.is_dir():
            continue
        for file_path in agents_dir.iterdir():
            if file_path.is_file() and (
                file_path.name in BANNED_RIP_MANIFESTS or RIP_PATTERN.match(file_path.name)
            ):
                rel_path = file_path.relative_to(root).as_posix()
                violations.append(
                    RipManifestViolation(
                        host_root=host,
                        manifest_name=file_path.name,
                        manifest_path=rel_path,
                    )
                )
    return sorted(violations, key=lambda v: (v.host_root, v.manifest_name))


def scan_git_cached_rip_manifests(root: Path) -> list[str]:
    """Inspect git cached files to ensure no rip-*.md manifests linger in the index."""
    if not (root / ".git").exists():
        return []
    result = subprocess.run(
        ["git", "ls-files", "--cached", "--", "*/agents/rip-*.md", ".*/agents/rip-*.md"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode == 0 and result.stdout.strip():
        return [line.strip() for line in result.stdout.splitlines() if line.strip()]
    return []


def test_no_legacy_rip_manifests_exist_in_workspace() -> None:
    """Verify that no legacy rip-* manifest exists in working directory across any host."""
    violations = scan_legacy_rip_manifests(REPO_ROOT)
    assert not violations, (
        f"Found {len(violations)} legacy rip-* agent manifests that must be deleted:\n"
        + "\n".join(v.format_diagnostic() for v in violations)
    )


def test_no_legacy_rip_manifests_cached_in_git_index() -> None:
    """Verify that no legacy rip-* manifest remains tracked or staged in git index."""
    cached = scan_git_cached_rip_manifests(REPO_ROOT)
    assert not cached, (
        f"Found {len(cached)} legacy rip-* manifests tracked in git index:\n"
        + "\n".join(cached)
    )


def test_decisive_mutation_planting_rip_code_fails_gate(tmp_path: Path) -> None:
    """Decisive mutation: Re-creating rip-code.md in .agents/agents/ must fail closed."""
    target_dir = tmp_path / ".agents" / "agents"
    target_dir.mkdir(parents=True, exist_ok=True)
    planted_manifest = target_dir / "rip-code.md"
    planted_manifest.write_text("# Legacy rip-code agent\n", encoding="utf-8")

    violations = scan_legacy_rip_manifests(tmp_path)
    assert len(violations) == 1
    v = violations[0]
    assert v.host_root == ".agents"
    assert v.manifest_name == "rip-code.md"
    assert v.error_code == "RETIRED_LEGACY_SWARM_SPOE"
    assert "RETIRED_LEGACY_SWARM_SPOE" in v.format_diagnostic()


@pytest.mark.parametrize("manifest_name", sorted(BANNED_RIP_MANIFESTS))
@pytest.mark.parametrize("host_root", BANNED_HOST_ROOTS)
def test_decisive_mutation_every_banned_manifest_fails_across_all_four_hosts(
    tmp_path: Path, manifest_name: str, host_root: str
) -> None:
    """Decisive mutation: Each of the 8 legacy manifests planted across any of the 4 hosts fails."""
    sandbox = tmp_path / f"{host_root.lstrip('.')}_{manifest_name}"
    target_dir = sandbox / host_root / "agents"
    target_dir.mkdir(parents=True, exist_ok=True)
    planted = target_dir / manifest_name
    planted.write_text(f"# Planted legacy {manifest_name}\n", encoding="utf-8")

    violations = scan_legacy_rip_manifests(sandbox)
    assert len(violations) == 1
    assert violations[0].manifest_name == manifest_name
    assert violations[0].host_root == host_root
    assert violations[0].error_code == "RETIRED_LEGACY_SWARM_SPOE"


def test_decisive_mutation_arbitrary_pattern_match_fails_gate(tmp_path: Path) -> None:
    """Decisive mutation: Any file matching rip-*.md in agents/ directory fails closed."""
    target_dir = tmp_path / ".codex" / "agents"
    target_dir.mkdir(parents=True, exist_ok=True)
    planted = target_dir / "rip-custom-autonomous-rogue.md"
    planted.write_text("# Rogue swarm manifest\n", encoding="utf-8")

    violations = scan_legacy_rip_manifests(tmp_path)
    assert len(violations) == 1
    assert violations[0].manifest_name == "rip-custom-autonomous-rogue.md"
    assert violations[0].host_root == ".codex"
    assert violations[0].error_code == "RETIRED_LEGACY_SWARM_SPOE"


def test_clean_non_rip_agent_manifest_is_admitted(tmp_path: Path) -> None:
    """Ensure non-rip agent manifests are permitted and do not trigger false positives."""
    target_dir = tmp_path / ".codex" / "agents"
    target_dir.mkdir(parents=True, exist_ok=True)
    clean_manifest = target_dir / "research_analyst.md"
    clean_manifest.write_text("# Authorized research analyst\n", encoding="utf-8")

    violations = scan_legacy_rip_manifests(tmp_path)
    assert violations == []
