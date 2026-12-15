"""Ports. Infrastructure implements these. AuthorityEffect: None."""

from __future__ import annotations

from typing import Protocol

from omega_engine_cognitive_operations.domain.apparatus_bureaus import BureauInfo
from omega_engine_cognitive_operations.domain.apparatus_directorates import DirectorateInfo
from omega_engine_cognitive_operations.domain.council_targeting import CouncilMemberDossier
from omega_engine_cognitive_operations.domain.events import DomainEvent
from omega_engine_cognitive_operations.domain.probe import Finding
from omega_engine_cognitive_operations.domain.refusal import Refusal
from omega_engine_cognitive_operations.domain.result import Result
from omega_engine_cognitive_operations.domain.value_objects import ProbeId


class SubjectReader(Protocol):
    def read(self, path: str) -> Result[bytes, Refusal]: ...


class BindingCatalog(Protocol):
    def bound_ids(self) -> Result[frozenset[str], Refusal]: ...


class EventLedger(Protocol):
    def append(self, events: tuple[DomainEvent, ...]) -> Result[None, Refusal]: ...

    def events_for(self, bout_id: str) -> tuple[DomainEvent, ...]: ...


class ProbeRunner(Protocol):
    def run(
        self,
        probe: ProbeId,
        path: str,
        source: str,
        bound_ids: frozenset[str] | None,
    ) -> Result[tuple[Finding, ...], Refusal]: ...


class ApparatusCatalogPort(Protocol):
    def load_directorate(self, directorate_id: str) -> Result[DirectorateInfo, Refusal]: ...

    def load_bureau(self, bureau_id: str) -> Result[BureauInfo, Refusal]: ...

    def load_council_dossier(self, actor_id: str) -> Result[CouncilMemberDossier, Refusal]: ...

    def list_all_dossiers(self) -> Result[tuple[str, ...], Refusal]: ...
