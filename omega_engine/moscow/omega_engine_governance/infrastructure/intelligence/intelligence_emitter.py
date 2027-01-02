"""Intelligence Stream & Morphism Emitter.

Pipes all council meeting events, stress test cochains, and contract audits
directly to _intelligence/ in dual-stream JSONL and Markdown formats.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import os
from datetime import datetime, timezone
from typing import Any, Dict, List


class IntelligenceEmitter:
    """Streams governance and stress-test events to _intelligence/ for categorical mining."""

    def __init__(self, workspace_root: str) -> None:
        self.workspace_root = workspace_root
        self.intel_root = os.path.join(workspace_root, "_ic", "nara", "legacy")
        self.meetings_dir = os.path.join(workspace_root, "_ic/fbi/council_meetings")
        self.stress_dir = os.path.join(workspace_root, "_ic/dia/stress_tests")
        self.morphisms_dir = os.path.join(workspace_root, "_ic/nga/morphisms")
        self.narratives_dir = os.path.join(workspace_root, "_ic/odni/narratives")

        for d in [self.meetings_dir, self.stress_dir, self.morphisms_dir, self.narratives_dir]:
            os.makedirs(d, exist_ok=True)

    def emit_meeting_session(self, session_id: str, council_name: str, events: List[Dict[str, Any]], minute_md: str) -> Dict[str, str]:
        """Emits dual-stream JSONL and Markdown for a finalized council meeting."""
        timestamp = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
        clean_name = council_name.lower().replace(" ", "_").replace("(", "").replace(")", "").replace("λ_ω", "lambda_omega")

        jsonl_filename = f"mtg_{clean_name}_{timestamp}_{session_id[:8]}.jsonl"
        md_filename = f"mtg_{clean_name}_{timestamp}_{session_id[:8]}.md"

        jsonl_path = os.path.join(self.meetings_dir, jsonl_filename)
        md_path = os.path.join(self.meetings_dir, md_filename)

        with open(jsonl_path, "w", encoding="utf-8") as f:
            for ev in events:
                f.write(json.dumps(ev, default=str) + "\n")

        with open(md_path, "w", encoding="utf-8") as f:
            f.write(minute_md)

        # Also register morphism record for mining
        self._record_morphism(
            morphism_type="CouncilDeliberationMorphism",
            source=f"Council:{council_name}",
            target="CanonicalMinute",
            event_count=len(events),
            session_id=session_id
        )

        return {"jsonl_path": jsonl_path, "md_path": md_path}

    def emit_stress_test_bout(self, scene_id: str, target: str, perturbations: List[Dict[str, Any]], narrative_md: str, receipt: Dict[str, Any]) -> Dict[str, str]:
        """Emits dual-stream JSONL cochain and Markdown narrative for a Woland stress-test bout."""
        timestamp = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")

        jsonl_filename = f"stress_{scene_id}_{timestamp}.jsonl"
        md_filename = f"stress_{scene_id}_{timestamp}.md"

        jsonl_path = os.path.join(self.stress_dir, jsonl_filename)
        md_path = os.path.join(self.stress_dir, md_filename)

        with open(jsonl_path, "w", encoding="utf-8") as f:
            for p in perturbations:
                f.write(json.dumps(p, default=str) + "\n")
            f.write(json.dumps({"receipt": receipt}, default=str) + "\n")

        with open(md_path, "w", encoding="utf-8") as f:
            f.write(narrative_md)

        # Record adversarial morphism / anti-morphism
        self._record_morphism(
            morphism_type="AdversarialStressAntiMorphism" if not receipt.get("passed", True) else "GovernanceDefenseMorphism",
            source=f"WolandScene:{scene_id}",
            target=target,
            event_count=len(perturbations),
            session_id=receipt.get("receipt_id", "unknown")
        )

        return {"jsonl_path": jsonl_path, "md_path": md_path}

    def _record_morphism(self, morphism_type: str, source: str, target: str, event_count: int, session_id: str) -> None:
        """Appends a categorical morphism/anti-morphism event for mining."""
        date_str = datetime.now(timezone.utc).strftime("%Y%m%d")
        morphism_file = os.path.join(self.morphisms_dir, f"morphisms_{date_str}.jsonl")

        record = {
            "timestamp": datetime.now(timezone.utc).isoformat(),
            "morphism_type": morphism_type,
            "source": source,
            "target": target,
            "event_count": event_count,
            "session_id": session_id,
            "authority_effect": "None"
        }

        with open(morphism_file, "a", encoding="utf-8") as f:
            f.write(json.dumps(record, default=str) + "\n")
