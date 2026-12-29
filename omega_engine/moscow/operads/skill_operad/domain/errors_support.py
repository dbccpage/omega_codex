from __future__ import annotations

from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Any, Callable, Generic, TypeVar, Union

T = TypeVar("T")
E = TypeVar("E")
U = TypeVar("U")
