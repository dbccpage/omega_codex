from __future__ import annotations

"""Evidence-bound experimental re-entry contracts; no production admission."""
from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES
from .campaign_profile import CampaignProfileV1, DEFAULT_PHASE_CAPS, PHASE_CAPS
from .campaign_profile import require_digest
from .harness_candidate_v1 import HarnessCandidateV1
from .experiment_spec_v1 import ExperimentSpecV1
from .evaluation_receipt_v1 import EvaluationReceiptV1
from .incumbent_decision_v1 import IncumbentDecisionV1
from .incumbent_decision import ConfirmationIndependencePolicy
from .research_evaluation_port import ResearchEvaluationPort
from .research_workspace_port import ResearchWorkspacePort
from .research_proposal_port import ResearchProposalPort

