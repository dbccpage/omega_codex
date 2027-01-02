"""Council skill inventory, cached dossier reader, and YAML binding encoder.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Sequence

import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    FORMS_SUBPATH,
)
from omega_engine_governance.domain.actor_corpus.actor_skill_binding import (
    Binding,
    Unbound,
    document,
)
from omega_engine_governance.domain.actor_corpus.social_graph import Actor

CANON_SKILLS_SUBPATH = Path("omega_engine_operads/skills")


def discover_skills(
    repo_root: Path, host: str = CANON_SKILLS_SUBPATH.parent.as_posix()
) -> list[str]:
    """Skill names under `<host>/skills`.

    The default host is the operads canon, `omega_engine_operads/skills`, not a
    host mirror such as `.agents`. A directory counts only if it contains a
    `SKILL.md`. `_shared/` and `_templates/` hold neither and are skipped by the
    glob rather than by a name check, so adding a third such directory needs no
    edit here.
    """
    skills_dir = repo_root / host / "skills"
    return sorted(path.parent.name for path in skills_dir.glob("*/SKILL.md"))


def render(
    bound: Sequence[Binding],
    unbound: Sequence[Unbound],
    actors: Sequence[Actor],
    skills: Sequence[str],
) -> str:
    record = document(
        bound,
        unbound,
        actors,
        skills,
        derived_from=FORMS_SUBPATH.as_posix(),
        skills_from=CANON_SKILLS_SUBPATH.as_posix(),
    )
    header = (
        "# Actor-skill binding -- generated, do not hand-edit.\n"
        "#\n"
        "# Rebuild with:\n"
        "#   python -m omega_engine_governance.frontend.cli.actor_skill_binding_cli --write\n"
        "#\n"
        "# The actor dossiers say who exists and omega_engine_operads/skills says what exists;\n"
        "# this file is the source of truth for who is competent at what. Skills\n"
        "# whose council cannot be read off their name are listed under `unbound`\n"
        "# with the councils they might belong to. That choice is an open\n"
        "# obligation, not an oversight. AuthorityEffect: None.\n"
    )
    body = yaml.safe_dump(record, sort_keys=False, allow_unicode=True, width=100)
    return header + body
