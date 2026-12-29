from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional
from .content_digest import ContentDigest


class AdmissionFacet(str, Enum):
    UNADMITTED = "Unadmitted"
    ADMITTED = "Admitted"
    RETIRED = "Retired"
