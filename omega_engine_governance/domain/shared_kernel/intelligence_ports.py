"""Intelligence Emitter Port Interface & Null Default.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Dict, List, Protocol


class IIntelligenceEmitter(Protocol):
    """Port for streaming governance intelligence and morphism artifacts."""

    def emit_meeting_session(
        self, session_id: str, council_name: str, events: List[Dict[str, Any]], minute_md: str
    ) -> Dict[str, str]:
        ...

    def emit_stress_test_bout(
        self, scene_id: str, target: str, perturbations: List[Dict[str, Any]], narrative_md: str, receipt: Dict[str, Any]
    ) -> Dict[str, str]:
        ...


class NullIntelligenceEmitter:
    """Default non-operational emitter when no external emitter is injected."""

    def emit_meeting_session(
        self, session_id: str, council_name: str, events: List[Dict[str, Any]], minute_md: str
    ) -> Dict[str, str]:
        return {}

    def emit_stress_test_bout(
        self, scene_id: str, target: str, perturbations: List[Dict[str, Any]], narrative_md: str, receipt: Dict[str, Any]
    ) -> Dict[str, str]:
        return {}
