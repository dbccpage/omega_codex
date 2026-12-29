from __future__ import annotations

'Validate a declared workflow against the operad it claims to compose over.\n\n`EPIC-OE-OEWAS-004` deliverable 1 asks for a `WorkflowGraphValidator` "checking\nport type connectivity, input/output colour matching, and unreachable node\nabsence", and deliverable 2 for a `CycleObstructionDetector`. Deliverable 2 is\nnot provided; the reason is stated below.\n\nA workflow in `omega_engine_operads/workflows/*.json` declares a signature -- `source_colours`\nand `target_colour` -- and a `pipeline` of `{slot, operation}` steps where each\noperation names a skill. That is exactly planar substitution: each step\nsubstitutes its skill into the given slot of the workflow composed so far. So\nvalidation is not a new algebra, it is `substitute` applied in sequence, and a\nworkflow is well-formed when every step is admissible and the result matches what\nthe workflow declared.\n\nMeasured against the three shipped workflows, **all three are broken**: five\noperations name skills that do not exist, and two workflows declare a signature\ntheir own pipeline cannot produce. Nothing had ever composed them.\n\nA pipeline is a sequence, not a graph. Step `k` substitutes into the composite\nbuilt by steps `0..k-1`, so there are no edges that could close a cycle.\nSubstituting the same operation into the same slot twice is ordinary sequential\ncomposition -- `(theta o_0 X) o_0 X` -- and is admissible whenever `X`\'s target\nis the colour at that slot of the composite built so far; `substitute` decides\nthat, like any other step. An earlier version reported every repeated\n`(slot, operation)` pair as a `CYCLE_OBSTRUCTION` with "no normal form". That was\nwrong: the composite exists and is computed. The same operation at a different\nslot is not that finding either. This module does not compute a cochain and\ndoes not report `Gamma_2`. Its findings are typed refusals of individual steps\n(unknown operation, slot out of range, colour mismatch), a non-`None` authority\neffect, an empty pipeline, and drift between the declared and the composed\ninput signature.\n\n`AuthorityEffect: None`. Validating a workflow is not authorising a run.\n'
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping
from .planar_substitution import OperadOperation, SubstitutionError
from .planar_substitution import substitute as _substitute
from .workflow_graph_support import REQUIRED_WORKFLOW_KEYS
from .workflow_error import WorkflowError
from .workflow_finding import WorkflowFinding
from .danger_signal_policy import DangerSignalPolicy
from .workflow_report import WorkflowReport
from .workflow_graph_support import _require_keys
from .workflow_graph_support import _pipeline_step
from .workflow_graph_support import validate_workflow
from .workflow_graph_support import unknown_operations
from .workflow_graph_support import _EXPORTS as __all__
