from __future__ import annotations

import copy as copy
import re as re
from collections.abc import Callable as Callable
from dataclasses import dataclass
from dataclasses import replace as replace

from omega_engine_operations.domain.rop.result import Err as Err
from omega_engine_operations.domain.rop.result import Ok as Ok

from ..contracts.typed_capabilities_v1 import (
    canonical_bytes as canonical_bytes,
)
from ..contracts.typed_capabilities_v1 import (
    digest_bytes as digest_bytes,
)
from ..contracts.typed_workflow_v1 import TypedWorkflowWireV1 as TypedWorkflowWireV1
from ..domain.entities.operation_v3 import OperationV3 as OperationV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3 as SkillDocumentV3
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1 as TypedWorkflowV1,
)
from ..domain.entities.typed_workflow import (
    WorkflowBindingV1 as WorkflowBindingV1,
)
from ..domain.entities.typed_workflow import (
    WorkflowInputV1 as WorkflowInputV1,
)
from ..domain.entities.typed_workflow import (
    WorkflowNodeV1 as WorkflowNodeV1,
)
from .commands.compile_catalog import (
    operation_content_bytes as operation_content_bytes,
)
from .commands.compile_catalog import (
    operation_content_digest as operation_content_digest,
)
from .dtos.api_error_dto import ApiErrorDTO as ApiErrorDTO
from .dtos.workflow_edge_dto import WorkflowEdgeDTO as WorkflowEdgeDTO
from .dtos.workflow_node_dto import WorkflowNodeDTO as WorkflowNodeDTO
from .dtos.workflow_validation_result_dto import (
    WorkflowValidationResultDTO,
)
from .queries.validate_workflows_query import (
    ValidateWorkflowsQuery as ValidateWorkflowsQuery,
)
from .typed_workflow_compiler_support import (
    _CODE as _CODE,
)
from .typed_workflow_compiler_support import (
    _bindings as _bindings,
)
from .typed_workflow_compiler_support import (
    _graph_query as _graph_query,
)
from .typed_workflow_compiler_support import (
    _lower_tree as _lower_tree,
)
from .typed_workflow_compiler_support import (
    _native_report as _native_report,
)
from .typed_workflow_compiler_support import (
    _pinned_nodes as _pinned_nodes,
)
from .typed_workflow_compiler_support import (
    _report_order as _report_order,
)
from .typed_workflow_compiler_support import (
    _report_shape as _report_shape,
)
from .typed_workflow_compiler_support import (
    _source_operations as _source_operations,
)
from .typed_workflow_compiler_support import (
    _strings as _strings,
)
from .typed_workflow_compiler_support import (
    _workflow_digest as _workflow_digest,
)
from .typed_workflow_compiler_support import (
    _workflow_snapshot as _workflow_snapshot,
)
from .typed_workflow_compiler_support import (
    compile_typed_workflow as compile_typed_workflow,
)
from .woland_candidate_plan import (
    CandidateInstructionPlanV01,
)
from .woland_candidate_plan import (
    PlanNodeV01 as PlanNodeV01,
)
from .woland_candidate_plan import (
    PlanRefusal as PlanRefusal,
)
from .woland_candidate_plan import (
    compile_candidate_plan as compile_candidate_plan,
)
from .woland_candidate_plan import (
    port_contract as port_contract,
)


@dataclass(frozen=True, slots=True)
class CompiledWorkflowV1:
    plan: CandidateInstructionPlanV01
    workflow_digest: str
    occurrence_order: tuple[str, ...]
    native_report: WorkflowValidationResultDTO
    holds_on: tuple[str, ...] = ()
    supplies_terms: tuple[str, ...] = ()

    def to_receipt(self, receipt_id: str) -> dict[str, object]:
        """Emit an AuthorityEffect: None receipt binding Terms holds_on and supplies_terms."""
        return {
            "schema_version": "oewas.compiled-workflow-receipt.v1",
            "receipt_id": receipt_id,
            "workflow_digest": self.workflow_digest,
            "plan_digest": self.plan.plan_digest,
            "holds_on": list(self.holds_on),
            "supplies_terms": list(self.supplies_terms),
            "authority_effect": "None",
        }
