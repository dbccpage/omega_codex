from __future__ import annotations

"Census of SKILL.md sizes against constants assigned by the live budget gate.\n\nThe gate is\n`omega_engine/moscow/operads/skill_operad/skill_compiler/budget_gate.py`\n(`GATE_SOURCE`). This module parses that file. It does not restate the ceilings.\nThe census does not read a gate from `.agents/operad`.\n\n`read_gate_terms` requires literal `DEFAULT_MAX_LINES` and `DEFAULT_MAX_BYTES`.\nThe governed names are the literal sequence assigned to `DEFAULT_GOVERNED`, or,\nwhen that name is absent, the literal sequence assigned to `SEED_GOVERNED`.\nThe live file assigns both: `SEED_GOVERNED = DEFAULT_GOVERNED`. That alias is\nnot a second list. A missing file is `GATE_ABSENT`. A file that assigns neither\ngoverned name is `GATE_UNREADABLE`.\n\n`governed_skills` in the gate lists garden directories when it runs. This census\ndoes not call that function, and it does not treat the historical five-name\nconstant as a headcount of the garden.\n\n`read_eval_bank_index` reads case ids from `eval_bank/cases.json`.\nIt does not run `eval_runner.py`. An index of ids is not a 16/16 pass.\n\nThis module does not define `SkillCompilerEngine`, `TruthBoundaryCanaryHarness`,\nor `GardenNaturalSelectionAuditor`.\n\nThe shrink-only ratchet is keyed by skill name. A new breach fails, a recorded\nbreach that grows fails, and a recorded breach that has been fixed fails until\nits entry is removed. A count-only baseline would let one breach replace another.\n\n`AuthorityEffect: None`. Measuring a skill does not decide whether it stays.\n"
import ast
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Mapping
from .skill_budget_census_support import BASELINE_SCHEMA
from .skill_budget_census_support import GATE_SOURCE
from .skill_budget_census_support import SKILL_ROOT
from .skill_budget_census_support import EVAL_BANK
from .skill_budget_census_support import EVAL_BANK_SCHEMA
from .skill_budget_census_support import _GOVERNED_NAMES
from .skill_budget_census_support import _LIMIT_NAMES
from .census_error import CensusError
from .skill_measurement import SkillMeasurement
from .gate_terms import GateTerms
from .eval_bank_index import EvalBankIndex
from .skill_budget_census_support import _static_value
from .skill_budget_census_support import _assigned_constant
from .skill_budget_census_support import _governed_sequence
from .skill_budget_census_support import _literal_limit
from .skill_budget_census_support import read_gate_terms
from .skill_budget_census_support import read_eval_bank_index
from .skill_budget_census_support import measure_garden
from .garden_census import GardenCensus
from .skill_budget_census_support import take_census
from .skill_budget_census_support import load_baseline
from .skill_budget_census_support import ratchet_violations
from .skill_budget_census_support import render_baseline
from .skill_budget_census_support import format_report
from .skill_budget_census_support import _EXPORTS as __all__
