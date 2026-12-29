from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence
from omega_engine.moscow.operads.domain.operad.colours import ADMITTED_FINITE_COLOURS

PROMPT_URI_PATTERN = re.compile(
    "^prompt://(?P<domain>[a-z0-9_-]+)/(?P<subdomain>[a-z0-9_-]+)/(?P<task>[a-z0-9_-]+)/(?P<stage>[a-z0-9_-]+)/(?P<prompt_id>[A-Za-z0-9_-]+)(?:/(?P<subprompt_id>[A-Za-z0-9_-]+))?$"
)
