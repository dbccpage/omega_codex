from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, List, Sequence, Tuple


def scan_candidate_ast_for_anti_skills(
    code_or_bytes: str | bytes,
) -> tuple[AstAntiSkillFinding, ...]:
    """Scans candidate Python code for anti-skill AST defects."""
    from .anti_skill_ast_visitor import AntiSkillAstVisitor
    from .ast_anti_skill_finding import AstAntiSkillFinding

    if isinstance(code_or_bytes, bytes):
        try:
            source = code_or_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            return (
                AstAntiSkillFinding(
                    kind="ANTI-ENCODING-DEFECT",
                    description=f"UTF-8 decoding defect: {exc}",
                    line_number=1,
                    column=0,
                    node_type="DecodeError",
                    severity="BLOCKER",
                ),
            )
    else:
        source = code_or_bytes
    if "diff --git" in source or (source.startswith("---") and "\n+++" in source):
        lines = []
        for line in source.splitlines():
            if line.startswith((
                "diff ", "index ", "---", "+++", "@@", "\\",
                "new file mode", "deleted file mode", "old mode", "new mode",
                "similarity index", "rename from", "rename to",
            )):
                continue
            if line.startswith(("+", " ")):
                lines.append(line[1:])
            elif line.startswith("-"):
                continue
            else:
                lines.append(line)
        source = "\n".join(lines)
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return (
            AstAntiSkillFinding(
                kind="ANTI-SYNTAX-ERROR",
                description=f"Python syntax error in candidate: {exc}",
                line_number=exc.lineno or 1,
                column=exc.offset or 0,
                node_type="SyntaxError",
                severity="BLOCKER",
            ),
        )
    visitor = AntiSkillAstVisitor()
    visitor.visit(tree)
    return tuple(visitor.findings)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .ast_anti_skill_finding import AstAntiSkillFinding
