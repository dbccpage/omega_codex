from __future__ import annotations

"""Per-skill memory: bounded, opt-in, and selected on evidence rather than taste.

## Why this is deliberately small

The estate's Context Protection rule exists because loading many files at once
is what breaks these sessions. A `MEMORY.md` in every one of 128 packages, read
at session start, is precisely the failure that rule was written to prevent. So:

- memory is granted to a **selected few**, not to the garden;
- it is read **only when that skill is invoked**, never at session start;
- it is **capped**, and the cap is enforced on write rather than hoped for;
- it lives on the same 30-day clock as the package that owns it.

## The selection method, and its refusal

Selection is by invocation count from `runs/skill_usage/`, which is the only
evidence of use this estate has. The method refuses rather than guesses when:

1. the ledger spans fewer days than the policy's minimum -- a count over a short
   window measures the sensor, not the skill;
2. too few skills clear the floor for a cohort to mean anything;
3. no skill clears it at all.

Measured on the day this was written: of six skills ever invoked, **one** clears
a floor of three (`auto-oe-autop`, 13), and three clear a floor of two. That is
not enough to select on, and the policy says so rather than granting memory to a
skill because it happened to run twice.

## Testing whether the method is right

Granting memory and then asserting it helped is not evidence. `record_cohort`
writes both the **granted** set and a **control** set -- the skills that came
closest to the floor without clearing it -- at the moment of the grant. A later
comparison of repeat-signal rates in `runs/skill_compiler/episodes/` between the
two sets is then a real comparison, because the control was chosen before the
outcome was known.

`AuthorityEffect: None`. A memory is an observation a skill made about its own
work. It certifies nothing and authorises nothing.
"""
import collections
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, NamedTuple
from omega_engine.moscow.operads.infrastructure.skill_garden.usage_ledger import (
    garden_roster,
    ledger_span,
    load_usage_events,
)
from .skill_memory_support import SKILLS_REL
from .skill_memory_support import MEMORY_NAME
from .skill_memory_support import COHORT_REL
from .skill_memory_support import MAX_LINES
from .skill_memory_support import MAX_BYTES
from .skill_memory_support import MIN_LEDGER_DAYS
from .skill_memory_support import INVOCATION_FLOOR
from .skill_memory_support import MIN_COHORT
from .skill_memory_support import HEADER
from .memory_refusal import MemoryRefusal
from .selection import Selection
from .skill_memory_support import memory_path
from .skill_memory_support import invocation_counts
from .skill_memory_support import select
from .skill_memory_support import _trim
from .skill_memory_support import read_memory
from .skill_memory_support import append_memory
from .skill_memory_support import record_cohort
